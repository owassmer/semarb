//! Decoders for authoritative external primary sources (NTPv4 with RFC 5905 offset/uncertainty
//! bounds, immutable issuer governing-artifact captures, S3 ListObjectsV2 XML & HTML index
//! structural link extraction, and official periodic releases).

use std::collections::BTreeSet;

use exact::name::{Party, Scoped, Source};
use exact::schema::Digest;
use serde_json::Value;
use view::Event;

use crate::num::unix_nanos_instant;
use crate::DecodeError;

const NTP_UNIX_OFFSET_SECS: u64 = 2_208_988_800;

/// The original bytes of a governing document fetched at the URL the channel names.
pub(crate) fn decode_issuer_document(channel: &str, payload: &[u8]) -> Vec<Event> {
    vec![view::RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"url", channel.as_bytes())),
        payload.to_vec(),
    )
    .into_event()]
}

/// A document recorded with a source bundle, named by its channel in the bundle's document
/// namespace, whichever origin recorded it.
pub(crate) fn decode_bundle_document(
    origin: &str,
    channel: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    if channel.is_empty() {
        return Err(DecodeError::new(
            origin,
            channel,
            "missing archived document identity",
        ));
    }
    Ok(vec![view::RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(
            crate::provenance::DOCUMENT_ORIGIN.as_bytes(),
            channel.as_bytes(),
        )),
        payload.to_vec(),
    )
    .into_event()])
}

pub(crate) fn decode_ntp(
    origin: &str,
    channel: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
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

    // Optional 16-byte trailer appended by capture (`i64 offset_ns || u64 uncertainty_ns`)
    // carrying exact RFC 5905 client-measured offset and half-RTT uncertainty bound.
    let (offset_ns, uncertainty_ns) = if payload.len() == 64 {
        let mut off_b = [0u8; 8];
        off_b.copy_from_slice(&payload[48..56]);
        let mut unc_b = [0u8; 8];
        unc_b.copy_from_slice(&payload[56..64]);
        (
            Some(i64::from_le_bytes(off_b)),
            Some(u64::from_le_bytes(unc_b)),
        )
    } else if payload.len() == 48 {
        (None, None)
    } else {
        return Err(DecodeError::new(
            origin,
            channel,
            format!(
                "unexpected NTP payload length {} (expected 48 or 64)",
                payload.len()
            ),
        ));
    };

    Ok(vec![Event::ClockReading {
        authority: Party::of(Scoped::of(b"party", b"cloudflare_ntp")),
        server_utc: unix_nanos_instant("cloudflare_ntp", total_ns),
        offset_ns,
        uncertainty_ns,
    }])
}

/// The content digest of a governing body kept in the blob store, received at the URL the
/// channel names.
pub(crate) fn decode_issuer_digest(
    origin: &str,
    channel: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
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
        version_tag: None,
        published_at: None,
        effective_at: None,
        supersedes: None,
        content_type: None,
        body: None,
        body_len: None,
        body_stored: false,
    }])
}

/// The recorder's receipt of one governing fetch: its URL, response headers and content digest.
pub(crate) fn decode_governing_envelope(
    origin: &str,
    channel: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(origin, channel, format!("governing json: {err}")))?;
    let source_url = val
        .get("source_url")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| DecodeError::new(origin, channel, "governing missing source_url"))?;
    let status_u64 = val
        .get("status")
        .and_then(Value::as_u64)
        .ok_or_else(|| DecodeError::new(origin, channel, "governing missing status"))?;
    let status = u16::try_from(status_u64)
        .map_err(|_| DecodeError::new(origin, channel, "governing status exceeds u16"))?;
    let source = Source::of(Scoped::of(b"url", source_url.as_bytes()));
    let observed_utc = val
        .get("observed_unix_ns")
        .and_then(Value::as_u64)
        .map(|ns| unix_nanos_instant("issuer", u128::from(ns)));

    if status == 404 || status == 410 {
        let detail = match val.get("detail").and_then(Value::as_str) {
            Some(d) => d.to_owned(),
            None => format!("HTTP {status}"),
        };
        return Ok(vec![Event::SourceUnavailable {
            source,
            status_code: status,
            detail,
            observed_utc,
        }]);
    }

    if status != 200 {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("unexpected governing HTTP status {status}"),
        ));
    }

    let sha_hex = val
        .get("sha256_hex")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, channel, "governing missing sha256_hex"))?;
    let expected_sha = parse_hex_32(origin, channel, sha_hex)?;
    let declared_body_len = match val.get("body_len") {
        Some(value) => Some(value.as_u64().ok_or_else(|| {
            DecodeError::new(origin, channel, "governing body_len must be a u64")
        })?),
        None => None,
    };
    // Legacy permanent records contain the original bytes inline. New records carry a compact
    // header whose body must be loaded from the tape's archive, never from the current checkout.
    // A header alone does not establish that its bytes are available or verified.
    let (body, body_len) = match val.get("body_b64") {
        Some(value) => {
            let encoded = value.as_str().ok_or_else(|| {
                DecodeError::new(origin, channel, "governing body_b64 must be a string")
            })?;
            let bytes = decode_base64(origin, channel, encoded)?;
            if view::source::sha256_digest(&bytes).bytes() != expected_sha {
                return Err(DecodeError::new(
                    origin,
                    channel,
                    "governing body SHA-256 mismatch against declared sha256_hex",
                ));
            }
            let actual_len = u64::try_from(bytes.len()).map_err(|_| {
                DecodeError::new(origin, channel, "governing body length exceeds u64")
            })?;
            if declared_body_len.is_some_and(|declared| declared != actual_len) {
                return Err(DecodeError::new(
                    origin,
                    channel,
                    "governing body length mismatch against declared body_len",
                ));
            }
            (Some(bytes), actual_len)
        }
        None => (
            None,
            declared_body_len
                .ok_or_else(|| DecodeError::new(origin, channel, "governing missing body_len"))?,
        ),
    };
    let digest = Digest::from_bytes(&expected_sha)
        .ok_or_else(|| DecodeError::new(origin, channel, "invalid 32-byte digest"))?;

    let version_tag = val
        .get("etag")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_owned);
    let published_at = val
        .get("published_unix_ns")
        .and_then(Value::as_u64)
        .map(|ns| unix_nanos_instant("issuer", u128::from(ns)));
    let effective_at = val
        .get("effective_unix_ns")
        .and_then(Value::as_u64)
        .map(|ns| unix_nanos_instant("issuer", u128::from(ns)));
    let supersedes =
        match val.get("supersedes_sha256_hex").and_then(Value::as_str) {
            Some(hex) if !hex.is_empty() => {
                let bytes = parse_hex_32(origin, channel, hex)?;
                Some(Digest::from_bytes(&bytes).ok_or_else(|| {
                    DecodeError::new(origin, channel, "invalid supersedes digest")
                })?)
            }
            _ => None,
        };
    let content_type = val
        .get("content_type")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_owned);

    if let Some(ref_url) = val.get("referred_by_url") {
        if !ref_url.is_null() {
            let s = ref_url.as_str().ok_or_else(|| {
                DecodeError::new(origin, channel, "governing referred_by_url must be string")
            })?;
            if s.is_empty() {
                return Err(DecodeError::new(
                    origin,
                    channel,
                    "governing referred_by_url must be non-empty",
                ));
            }
        }
    }
    if let Some(ref_sha) = val.get("referred_by_sha256_hex") {
        if !ref_sha.is_null() {
            let hex = ref_sha.as_str().ok_or_else(|| {
                DecodeError::new(
                    origin,
                    channel,
                    "governing referred_by_sha256_hex must be string",
                )
            })?;
            let _ = parse_hex_32(origin, channel, hex)?;
        }
    }

    Ok(vec![Event::SourceServed {
        source,
        digest,
        version_tag,
        published_at,
        effective_at,
        supersedes,
        content_type,
        body,
        body_len: Some(body_len),
        body_stored: false,
    }])
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_hex_32(origin: &str, channel: &str, hex: &str) -> Result<[u8; 32], DecodeError> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("expected 64-char sha256 hex, got {}", bytes.len()),
        ));
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = hex_nibble(bytes[i * 2])
            .ok_or_else(|| DecodeError::new(origin, channel, "invalid sha256 hex char"))?;
        let lo = hex_nibble(bytes[i * 2 + 1])
            .ok_or_else(|| DecodeError::new(origin, channel, "invalid sha256 hex char"))?;
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

/// The channel a recorder writes the summary of each crawl of a declared governing root on,
/// under the root's origin. A declaration that lists governing roots binds it to
/// [`crate::Reader::GoverningRootSummary`].
pub const GOVERNING_ROOT_CHANNEL: &str = "http/governing_root";

/// Validate a permanent [`GOVERNING_ROOT_CHANNEL`] archive scan summary frame emitted by any
/// declared governing-root worker (zero venue names required in `codec`).
pub fn decode_governing_root_summary(
    origin: &str,
    channel: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(origin, channel, format!("governing_root json: {err}")))?;
    let declared_origin = val
        .get("origin")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| DecodeError::new(origin, channel, "governing_root missing origin"))?;
    if declared_origin != origin {
        return Err(DecodeError::new(
            origin,
            channel,
            format!("governing_root origin mismatch: {declared_origin:?} != {origin:?}"),
        ));
    }
    if val
        .get("root_name")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .is_none()
    {
        return Err(DecodeError::new(
            origin,
            channel,
            "governing_root missing root_name",
        ));
    }
    match val.get("kind").and_then(Value::as_str) {
        Some("s3_list_v2" | "html_index" | "json_index" | "daily_documents") => {}
        other => {
            return Err(DecodeError::new(
                origin,
                channel,
                format!("governing_root invalid kind {other:?}"),
            ))
        }
    }
    let status_u64 = val
        .get("status")
        .and_then(Value::as_u64)
        .ok_or_else(|| DecodeError::new(origin, channel, "governing_root missing status"))?;
    if u16::try_from(status_u64).is_err() {
        return Err(DecodeError::new(
            origin,
            channel,
            "governing_root status exceeds u16",
        ));
    }
    if val.get("discovered").and_then(Value::as_u64).is_none()
        || val.get("enqueued").and_then(Value::as_u64).is_none()
        || val.get("observed_unix_ns").and_then(Value::as_u64).is_none()
    {
        return Err(DecodeError::new(
            origin,
            channel,
            "governing_root missing discovered/enqueued/observed_unix_ns",
        ));
    }
    Ok(Vec::new())
}

/// Decoded single page of an AWS S3 `ListObjectsV2` XML response (`<ListBucketResult>`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct S3ListPage {
    pub keys: Vec<String>,
    pub is_truncated: bool,
    pub next_continuation_token: Option<String>,
}

const UPPER_HEX: &[u8; 16] = b"0123456789ABCDEF";

fn is_rfc3986_unreserved(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~')
}

/// RFC 3986 percent-encoding for a URI path (preserving `'/'` segment separators).
pub fn percent_encode_uri_path(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for &b in raw.as_bytes() {
        if is_rfc3986_unreserved(b) || b == b'/' {
            out.push(char::from(b));
        } else {
            out.push('%');
            out.push(char::from(UPPER_HEX[usize::from(b >> 4)]));
            out.push(char::from(UPPER_HEX[usize::from(b & 0x0f)]));
        }
    }
    out
}

/// RFC 3986 percent-encoding for a URI query parameter value (encoding `'/'`, `'+'`, `'='`, `'&'`, etc.).
pub fn percent_encode_query_value(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for &b in raw.as_bytes() {
        if is_rfc3986_unreserved(b) {
            out.push(char::from(b));
        } else {
            out.push('%');
            out.push(char::from(UPPER_HEX[usize::from(b >> 4)]));
            out.push(char::from(UPPER_HEX[usize::from(b & 0x0f)]));
        }
    }
    out
}

/// Unescape standard XML/HTML character references (`&amp;`, `&lt;`, `&gt;`, `&quot;`, `&apos;`,
/// `&#NNN;`, `&#xHHH;`).
pub fn xml_unescape(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'&' {
            let mut semi = None;
            let limit = (i + 12).min(bytes.len());
            let mut j = i + 1;
            while j < limit {
                if bytes[j] == b';' {
                    semi = Some(j);
                    break;
                }
                if bytes[j] == b'&' || bytes[j] == b'<' || bytes[j].is_ascii_whitespace() {
                    break;
                }
                j += 1;
            }
            if let Some(end) = semi {
                let ent = &bytes[i + 1..end];
                let decoded: Option<char> = match ent {
                    b"amp" => Some('&'),
                    b"lt" => Some('<'),
                    b"gt" => Some('>'),
                    b"quot" => Some('"'),
                    b"apos" => Some('\''),
                    _ => {
                        if ent.len() >= 2 && ent[0] == b'#' {
                            let parsed = if ent.len() >= 3 && (ent[1] == b'x' || ent[1] == b'X') {
                                match std::str::from_utf8(&ent[2..]) {
                                    Ok(s) => match u32::from_str_radix(s, 16) {
                                        Ok(cp) => char::from_u32(cp),
                                        Err(_) => None,
                                    },
                                    Err(_) => None,
                                }
                            } else {
                                match std::str::from_utf8(&ent[1..]) {
                                    Ok(s) => match s.parse::<u32>() {
                                        Ok(cp) => char::from_u32(cp),
                                        Err(_) => None,
                                    },
                                    Err(_) => None,
                                }
                            };
                            parsed
                        } else {
                            None
                        }
                    }
                };
                if let Some(ch) = decoded {
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    i = end + 1;
                    continue;
                }
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn bytes_match_at(haystack: &[u8], pos: usize, needle: &[u8]) -> bool {
    match pos.checked_add(needle.len()) {
        Some(end) => match haystack.get(pos..end) {
            Some(slice) => slice == needle,
            None => false,
        },
        None => false,
    }
}

fn bytes_match_ascii_ci(haystack: &[u8], pos: usize, needle: &[u8]) -> bool {
    match pos.checked_add(needle.len()) {
        Some(end) => match haystack.get(pos..end) {
            Some(slice) => slice.eq_ignore_ascii_case(needle),
            None => false,
        },
        None => false,
    }
}

fn find_bytes_from(haystack: &[u8], start: usize, needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || start >= haystack.len() {
        return None;
    }
    let mut pos = start;
    while pos + needle.len() <= haystack.len() {
        if &haystack[pos..pos + needle.len()] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

fn local_xml_name(raw: &[u8]) -> &[u8] {
    let mut last_colon = None;
    for (idx, &b) in raw.iter().enumerate() {
        if b == b':' {
            last_colon = Some(idx);
        }
    }
    match last_colon {
        Some(idx) => &raw[idx + 1..],
        None => raw,
    }
}

/// Strictly parse an AWS S3 `ListObjectsV2` XML response (`<ListBucketResult>`) into keys and
/// pagination continuation state (zero regex, zero silent truncation).
pub fn parse_s3_list_v2_xml(xml: &[u8]) -> Result<S3ListPage, DecodeError> {
    let mut stack: Vec<Vec<u8>> = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    let mut saw_root = false;
    let mut saw_truncated = false;
    let mut is_truncated = false;
    let mut next_continuation_token: Option<String> = None;
    let mut text_buf: Vec<u8> = Vec::new();

    let mut i = 0usize;
    while i < xml.len() {
        if xml[i] == b'<' {
            // Skip processing instructions `<?...?>`, comments `<!--...-->`, and CDATA.
            if bytes_match_at(xml, i, b"<!--") {
                let end = find_bytes_from(xml, i + 4, b"-->")
                    .ok_or_else(|| DecodeError::new("s3", "s3_list_v2", "unterminated XML comment"))?;
                i = end + 3;
                continue;
            }
            if bytes_match_at(xml, i, b"<?") {
                let end = find_bytes_from(xml, i + 2, b"?>")
                    .ok_or_else(|| DecodeError::new("s3", "s3_list_v2", "unterminated XML PI"))?;
                i = end + 2;
                continue;
            }
            if bytes_match_at(xml, i, b"<![CDATA[") {
                let end = find_bytes_from(xml, i + 9, b"]]>")
                    .ok_or_else(|| DecodeError::new("s3", "s3_list_v2", "unterminated XML CDATA"))?;
                text_buf.extend_from_slice(&xml[i + 9..end]);
                i = end + 3;
                continue;
            }
            let gt = find_bytes_from(xml, i + 1, b">")
                .ok_or_else(|| DecodeError::new("s3", "s3_list_v2", "unterminated XML tag"))?;
            let inside = &xml[i + 1..gt];
            if inside.is_empty() {
                return Err(DecodeError::new("s3", "s3_list_v2", "empty XML tag"));
            }
            if inside[0] == b'/' {
                let raw_name = inside[1..].trim_ascii();
                let local = local_xml_name(raw_name);
                let popped = stack.pop().ok_or_else(|| {
                    DecodeError::new("s3", "s3_list_v2", "unexpected closing XML tag")
                })?;
                if popped.as_slice() != local {
                    return Err(DecodeError::new(
                        "s3",
                        "s3_list_v2",
                        "mismatched closing XML tag",
                    ));
                }
                let text = std::str::from_utf8(&text_buf)
                    .map_err(|_| DecodeError::new("s3", "s3_list_v2", "non-UTF-8 XML text"))?;
                if stack.len() == 2
                    && stack[0].as_slice() == b"ListBucketResult"
                    && stack[1].as_slice() == b"Contents"
                    && local == b"Key"
                {
                    let key = xml_unescape(text);
                    if !key.is_empty() {
                        keys.push(key);
                    }
                } else if stack.len() == 1 && stack[0].as_slice() == b"ListBucketResult" {
                    if local == b"IsTruncated" {
                        saw_truncated = true;
                        match text.trim() {
                            "true" => is_truncated = true,
                            "false" => is_truncated = false,
                            other => {
                                return Err(DecodeError::new(
                                    "s3",
                                    "s3_list_v2",
                                    format!("invalid IsTruncated value {other:?}"),
                                ))
                            }
                        }
                    } else if local == b"NextContinuationToken" {
                        let tok = xml_unescape(text.trim());
                        if !tok.is_empty() {
                            next_continuation_token = Some(tok);
                        }
                    }
                }
                text_buf.clear();
            } else {
                let self_closing = inside.last() == Some(&b'/');
                let trimmed = if self_closing {
                    &inside[..inside.len() - 1]
                } else {
                    inside
                };
                let mut name_end = 0usize;
                while name_end < trimmed.len() && !trimmed[name_end].is_ascii_whitespace() {
                    name_end += 1;
                }
                let local = local_xml_name(&trimmed[..name_end]);
                if stack.is_empty() {
                    if local != b"ListBucketResult" {
                        return Err(DecodeError::new(
                            "s3",
                            "s3_list_v2",
                            "expected ListBucketResult root element",
                        ));
                    }
                    saw_root = true;
                }
                if !self_closing {
                    stack.push(local.to_vec());
                    text_buf.clear();
                }
            }
            i = gt + 1;
        } else {
            text_buf.push(xml[i]);
            i += 1;
        }
    }

    if !saw_root || !stack.is_empty() {
        return Err(DecodeError::new(
            "s3",
            "s3_list_v2",
            "incomplete or missing ListBucketResult XML document",
        ));
    }
    if !saw_truncated {
        return Err(DecodeError::new(
            "s3",
            "s3_list_v2",
            "ListBucketResult missing IsTruncated element",
        ));
    }
    if is_truncated && next_continuation_token.is_none() {
        return Err(DecodeError::new(
            "s3",
            "s3_list_v2",
            "IsTruncated=true without NextContinuationToken",
        ));
    }

    Ok(S3ListPage {
        keys,
        is_truncated,
        next_continuation_token,
    })
}

fn is_rfc3986_path_safe(b: u8) -> bool {
    is_rfc3986_unreserved(b)
        || matches!(
            b,
            b'/' | b':'
                | b'@'
                | b'!'
                | b'$'
                | b'&'
                | b'\''
                | b'('
                | b')'
                | b'*'
                | b'+'
                | b','
                | b';'
                | b'='
        )
}

/// Percent-encode raw illegal URI path bytes (e.g. spaces in `<a href="/media/14916/CME 11-12-26 ...">`)
/// while preserving valid path separators and existing `%XX` escapes without double-encoding.
pub fn encode_uri_path_preserving_escapes(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'%'
            && bytes.get(i + 1).is_some_and(u8::is_ascii_hexdigit)
            && bytes.get(i + 2).is_some_and(u8::is_ascii_hexdigit)
        {
            out.push('%');
            out.push(char::from(bytes[i + 1]));
            out.push(char::from(bytes[i + 2]));
            i += 3;
            continue;
        }
        if is_rfc3986_path_safe(b) {
            out.push(char::from(b));
        } else {
            out.push('%');
            out.push(char::from(UPPER_HEX[usize::from(b >> 4)]));
            out.push(char::from(UPPER_HEX[usize::from(b & 0x0f)]));
        }
        i += 1;
    }
    out
}

/// Strip `<script ...>...</script>` elements from HTML bytes solely for semantic content-change
/// fingerprinting (so per-request CDN/analytics script nonces never fabricate false revisions,
/// while genuine document/status text changes always trigger a new stored revision of raw bytes).
pub fn strip_html_scripts(html: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(html.len());
    let mut i = 0usize;
    while i < html.len() {
        if html[i] == b'<'
            && bytes_match_ascii_ci(html, i, b"<script")
            && html
                .get(i + 7)
                .is_some_and(|b| b.is_ascii_whitespace() || *b == b'>')
        {
            let mut j = i + 7;
            while j < html.len() {
                if bytes_match_ascii_ci(html, j, b"</script>") {
                    j += 9;
                    break;
                }
                j += 1;
            }
            i = j;
            continue;
        }
        out.push(html[i]);
        i += 1;
    }
    out
}

fn normalize_url_path(path: &str) -> String {
    let trailing_slash = path.len() > 1 && path.as_bytes().last() == Some(&b'/');
    let mut segs: Vec<&str> = Vec::new();
    for seg in path.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                let _ = segs.pop();
            }
            other => segs.push(other),
        }
    }
    if segs.is_empty() {
        return "/".to_owned();
    }
    let mut out = String::new();
    for seg in segs {
        out.push('/');
        out.push_str(seg);
    }
    if trailing_slash {
        out.push('/');
    }
    out
}

fn resolve_relative_https_url(base_url: &str, raw_href: &str) -> Option<String> {
    let trimmed = raw_href.trim();
    if trimmed.is_empty() {
        return None;
    }
    // Strip URL fragment (`#...`).
    let without_frag = match trimmed.split_once('#') {
        Some((before, _)) => before.trim(),
        None => trimmed,
    };
    if without_frag.is_empty() {
        return None;
    }
    let (base_scheme, base_rest) = base_url.split_once("://")?;
    if !base_scheme.eq_ignore_ascii_case("https") || base_rest.is_empty() {
        return None;
    }
    let (base_authority, base_tail) = match base_rest.split_once('/') {
        Some((auth, tail)) => (auth, format!("/{tail}")),
        None => (base_rest, "/".to_owned()),
    };
    if base_authority.is_empty() {
        return None;
    }
    let base_path = match base_tail.split_once('?') {
        Some((p, _)) => p,
        None => base_tail.as_str(),
    };

    if let Some((scheme, rest)) = without_frag.split_once("://") {
        if scheme.eq_ignore_ascii_case("https") && !rest.is_empty() {
            let (auth, tail) = match rest.split_once('/') {
                Some((a, t)) => (a, format!("/{t}")),
                None => (rest, "/".to_owned()),
            };
            let (p, q) = match tail.split_once('?') {
                Some((p, q)) => (p, Some(q)),
                None => (tail.as_str(), None),
            };
            let enc = encode_uri_path_preserving_escapes(&normalize_url_path(p));
            return Some(match q {
                Some(qs) => format!("https://{auth}{enc}?{qs}"),
                None => format!("https://{auth}{enc}"),
            });
        }
        return None;
    }

    let wb = without_frag.as_bytes();
    if wb.len() >= 2 && wb[0] == b'/' && wb[1] == b'/' {
        let rest = &without_frag[2..];
        let (auth, tail) = match rest.split_once('/') {
            Some((a, t)) => (a, format!("/{t}")),
            None => (rest, "/".to_owned()),
        };
        let (p, q) = match tail.split_once('?') {
            Some((p, q)) => (p, Some(q)),
            None => (tail.as_str(), None),
        };
        let enc = encode_uri_path_preserving_escapes(&normalize_url_path(p));
        return Some(match q {
            Some(qs) => format!("https://{auth}{enc}?{qs}"),
            None => format!("https://{auth}{enc}"),
        });
    }

    // Reject non-HTTP URI schemes (`mailto:`, `javascript:`, `tel:`, `data:`, etc.).
    for &b in wb {
        if b == b':' {
            return None;
        }
        if b == b'/' || b == b'?' {
            break;
        }
    }

    if wb[0] == b'/' {
        let (p, q) = match without_frag.split_once('?') {
            Some((p, q)) => (p, Some(q)),
            None => (without_frag, None),
        };
        let norm = encode_uri_path_preserving_escapes(&normalize_url_path(p));
        return Some(match q {
            Some(qs) => format!("https://{base_authority}{norm}?{qs}"),
            None => format!("https://{base_authority}{norm}"),
        });
    }

    if wb[0] == b'?' {
        let norm_base = encode_uri_path_preserving_escapes(base_path);
        return Some(format!("https://{base_authority}{norm_base}{without_frag}"));
    }

    let base_dir = match base_path.rsplit_once('/') {
        Some((dir, _)) => format!("{dir}/"),
        None => "/".to_owned(),
    };
    let (rel_p, q) = match without_frag.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (without_frag, None),
    };
    let joined = format!("{base_dir}{rel_p}");
    let norm = encode_uri_path_preserving_escapes(&normalize_url_path(&joined));
    Some(match q {
        Some(qs) => format!("https://{base_authority}{norm}?{qs}"),
        None => format!("https://{base_authority}{norm}"),
    })
}

/// Structurally extract and resolve every `https://` `<a href="...">` URL from an HTML index
/// document relative to `base_url`, deduplicated in deterministic document order.
pub fn extract_html_href_urls(base_url: &str, html: &[u8]) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut i = 0usize;
    while i < html.len() {
        if html[i] != b'<' {
            i += 1;
            continue;
        }
        if bytes_match_at(html, i, b"<!--") {
            match find_bytes_from(html, i + 4, b"-->") {
                Some(end) => {
                    i = end + 3;
                    continue;
                }
                None => break,
            }
        }
        if bytes_match_ascii_ci(html, i, b"<script")
            && html
                .get(i + 7)
                .is_some_and(|b| b.is_ascii_whitespace() || *b == b'>')
        {
            let mut j = i + 7;
            while j < html.len() {
                if bytes_match_ascii_ci(html, j, b"</script>") {
                    j += 9;
                    break;
                }
                j += 1;
            }
            i = j;
            continue;
        }
        if bytes_match_ascii_ci(html, i, b"<style")
            && html
                .get(i + 6)
                .is_some_and(|b| b.is_ascii_whitespace() || *b == b'>')
        {
            let mut j = i + 6;
            while j < html.len() {
                if bytes_match_ascii_ci(html, j, b"</style>") {
                    j += 8;
                    break;
                }
                j += 1;
            }
            i = j;
            continue;
        }

        // Check for anchor opening tag `<a` followed by ASCII whitespace.
        let is_anchor = html.get(i + 1).is_some_and(|b| *b == b'a' || *b == b'A')
            && html.get(i + 2).is_some_and(u8::is_ascii_whitespace);
        if !is_anchor {
            i += 1;
            continue;
        }

        let mut j = i + 3;
        while j < html.len() {
            while j < html.len() && html[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= html.len() || html[j] == b'>' {
                break;
            }
            if html[j] == b'/' {
                j += 1;
                continue;
            }
            let name_start = j;
            while j < html.len()
                && !html[j].is_ascii_whitespace()
                && html[j] != b'='
                && html[j] != b'>'
                && html[j] != b'/'
            {
                j += 1;
            }
            let attr_name = &html[name_start..j];
            while j < html.len() && html[j].is_ascii_whitespace() {
                j += 1;
            }
            let mut attr_val: Option<&[u8]> = None;
            if j < html.len() && html[j] == b'=' {
                j += 1;
                while j < html.len() && html[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < html.len() && (html[j] == b'"' || html[j] == b'\'') {
                    let quote = html[j];
                    j += 1;
                    let val_start = j;
                    while j < html.len() && html[j] != quote {
                        j += 1;
                    }
                    attr_val = Some(&html[val_start..j]);
                    if j < html.len() {
                        j += 1;
                    }
                } else {
                    let val_start = j;
                    while j < html.len() && !html[j].is_ascii_whitespace() && html[j] != b'>' {
                        j += 1;
                    }
                    attr_val = Some(&html[val_start..j]);
                }
            }
            if attr_name.eq_ignore_ascii_case(b"href") {
                if let Some(raw_bytes) = attr_val {
                    if let Ok(raw_str) = std::str::from_utf8(raw_bytes) {
                        let unescaped = xml_unescape(raw_str);
                        if let Some(resolved) = resolve_relative_https_url(base_url, &unescaped) {
                            if seen.insert(resolved.clone()) {
                                out.push(resolved);
                            }
                        }
                    }
                }
            }
        }
        i = if j < html.len() { j + 1 } else { html.len() };
    }
    out
}

fn b64_val(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

fn decode_base64(origin: &str, channel: &str, input: &str) -> Result<Vec<u8>, DecodeError> {
    let bytes = input.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return Err(DecodeError::new(origin, channel, "invalid base64 length"));
    }
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
    let mut i = 0;
    while i < bytes.len() {
        let a = b64_val(bytes[i])
            .ok_or_else(|| DecodeError::new(origin, channel, "invalid base64 char"))?;
        let b = b64_val(bytes[i + 1])
            .ok_or_else(|| DecodeError::new(origin, channel, "invalid base64 char"))?;
        out.push((a << 2) | (b >> 4));
        if bytes[i + 2] != b'=' {
            let c = b64_val(bytes[i + 2])
                .ok_or_else(|| DecodeError::new(origin, channel, "invalid base64 char"))?;
            out.push((b << 4) | (c >> 2));
            if bytes[i + 3] != b'=' {
                let d = b64_val(bytes[i + 3])
                    .ok_or_else(|| DecodeError::new(origin, channel, "invalid base64 char"))?;
                out.push((c << 6) | d);
            }
        } else if bytes[i + 3] != b'=' {
            return Err(DecodeError::new(origin, channel, "invalid base64 padding"));
        }
        i += 4;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn s3_list_v2_xml_parses_real_spaces_commas_entities_and_pagination() {
        let xml = br#"<?xml version="1.0" encoding="UTF-8"?>
<ListBucketResult xmlns="http://s3.amazonaws.com/doc/2006-03-01/">
  <Name>ludlow-filings</Name>
  <Prefix></Prefix>
  <KeyCount>2</KeyCount>
  <MaxKeys>1000</MaxKeys>
  <IsTruncated>true</IsTruncated>
  <NextContinuationToken>tok+1/2==&amp;next</NextContinuationToken>
  <Contents>
    <Key>2026-07-01_Ludlow_Public_RFQ Functionality, Combination Contracts (v1) &amp; Rules.pdf</Key>
    <Size>12345</Size>
  </Contents>
  <Contents>
    <Key>2026-08-01/Rulebook_Chapter_1.pdf</Key>
    <Size>678</Size>
  </Contents>
</ListBucketResult>"#;
        let page = parse_s3_list_v2_xml(xml).expect("parse s3 xml");
        assert!(page.is_truncated);
        assert_eq!(
            page.next_continuation_token.as_deref(),
            Some("tok+1/2==&next")
        );
        assert_eq!(
            page.keys,
            vec![
                "2026-07-01_Ludlow_Public_RFQ Functionality, Combination Contracts (v1) & Rules.pdf",
                "2026-08-01/Rulebook_Chapter_1.pdf",
            ]
        );
        assert_eq!(
            percent_encode_uri_path(&page.keys[0]),
            "2026-07-01_Ludlow_Public_RFQ%20Functionality%2C%20Combination%20Contracts%20%28v1%29%20%26%20Rules.pdf"
        );
        assert_eq!(
            percent_encode_uri_path(&page.keys[1]),
            "2026-08-01/Rulebook_Chapter_1.pdf"
        );
        assert_eq!(
            percent_encode_query_value("tok+1/2==&next"),
            "tok%2B1%2F2%3D%3D%26next"
        );

        // Adversarial: IsTruncated=true without NextContinuationToken MUST fail closed.
        let bad = br#"<ListBucketResult><IsTruncated>true</IsTruncated></ListBucketResult>"#;
        assert!(parse_s3_list_v2_xml(bad).is_err());

        // Adversarial: wrong root element MUST fail closed.
        let wrong_root = br#"<Error><Code>AccessDenied</Code></Error>"#;
        assert!(parse_s3_list_v2_xml(wrong_root).is_err());
    }

    #[test]
    fn html_href_extractor_resolves_relative_root_absolute_and_ignores_scripts_comments() {
        let html = br#"<!doctype html>
<html>
<head>
  <script>var x = '<a href="/rulebook/ignored.pdf">bad</a>';</script>
</head>
<body>
  <!-- <a href="/rulebook/commented.pdf">bad</a> -->
  <A class="doc" HREF="/rulebook/CME/I/1.pdf#page=2">Ch 1</A>
  <a href='chapters/ch2.html?v=1&amp;lang=en'>Ch 2</a>
  <a href="../files/cme-group-Rule-576.pdf">Rule 576</a>
  <a href="https://www.cmegroup.com/rulebook/CME/I/1.pdf">Dup Ch 1</a>
  <a href="//www.cmegroup.com/rulebook/CME/II/2.pdf">Scheme-rel</a>
  <a href="javascript:void(0)">JS</a>
  <a href="mailto:rules@example.com">Mail</a>
  <a href="http://insecure.example.com/bad.pdf">HTTP</a>
</body>
</html>"#;
        let urls = extract_html_href_urls("https://www.cmegroup.com/rulebook/CME/", html);
        assert_eq!(
            urls,
            vec![
                "https://www.cmegroup.com/rulebook/CME/I/1.pdf",
                "https://www.cmegroup.com/rulebook/CME/chapters/ch2.html?v=1&lang=en",
                "https://www.cmegroup.com/rulebook/files/cme-group-Rule-576.pdf",
                "https://www.cmegroup.com/rulebook/CME/II/2.pdf",
            ]
        );
    }

    #[test]
    fn governing_root_summary_decoder_accepts_valid_and_rejects_mismatch() {
        let ok_payload = br#"{"origin":"ludlow","root_name":"filings","kind":"s3_list_v2","status":200,"discovered":283,"enqueued":283,"observed_unix_ns":1796880000000000000}"#;
        assert!(
            decode_governing_root_summary("ludlow", "http/governing_root", ok_payload)
                .expect("valid summary")
                .is_empty()
        );
        assert!(decode_governing_root_summary("other", "http/governing_root", ok_payload).is_err());
    }

    #[test]
    fn real_archived_ludlow_s3_xml_parses_all_283_keys_and_manifests_verify_provenance() {
        let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let xml_path = repo_root.join(
            "rows/evidence/sources/52c75c4416d585a3d3925b41ec26578159ac16a18c74d03cd3d007a2cf9d9bff.xml",
        );
        let xml = std::fs::read(&xml_path).expect("read archived ludlow S3 XML");
        let page = parse_s3_list_v2_xml(&xml).expect("parse real ludlow S3 XML");
        assert!(!page.is_truncated);
        assert_eq!(page.keys.len(), 283, "expected all 283 Ludlow S3 keys");
        for key in &page.keys {
            let encoded = percent_encode_uri_path(key);
            assert!(
                !encoded.as_bytes().iter().any(|b| matches!(b, b' ' | b',' | b'(' | b')')),
                "unencoded special char in {encoded:?}"
            );
        }

        // Verify both new declarative governing-root manifests decode cleanly and cite real files on disk.
        for fname in ["ludlow.json", "cme.json", "cftc.json"] {
            let evs = crate::terms::load_venue_terms_file(&repo_root.join("rows/sources").join(fname))
                .expect("decode manifest");
            assert_eq!(evs.len(), 2, "{fname} must declare rate_quota + feed_manifest");
            for ev in evs {
                if let Event::VenueTermDeclared(rec) = ev {
                    assert!(!rec.provenance.is_empty());
                    for cit in &rec.provenance {
                        let p = repo_root.join("rows/evidence").join(&cit.file);
                        assert!(p.is_file(), "missing provenance file {}", p.display());
                    }
                } else {
                    panic!("expected VenueTermDeclared");
                }
            }
        }
    }

    #[test]
    fn html_href_encodes_spaces_without_double_encoding_and_script_strip_detects_real_status_change()
    {
        let html = br#"<html><body>
            <a href="/media/14916/CME 11-12-26 PLN POLSTR IRS Submission/download">Download</a>
            <a href="/filings/ptc/already%20encoded.xlsx">Exhibit</a>
        </body></html>"#;
        let urls = extract_html_href_urls(
            "https://www.cftc.gov/IndustryOversight/IndustryFilings/ClearingOrganizationProducts/67767",
            html,
        );
        assert_eq!(
            urls,
            vec![
                "https://www.cftc.gov/media/14916/CME%2011-12-26%20PLN%20POLSTR%20IRS%20Submission/download",
                "https://www.cftc.gov/filings/ptc/already%20encoded.xlsx",
            ]
        );

        let page_v1a = br#"<html><body><p>Status: Certified</p><script>window.__CF={r:'aaa'}</script></body></html>"#;
        let page_v1b = br#"<html><body><p>Status: Certified</p><script>window.__CF={r:'bbb'}</script></body></html>"#;
        let page_v2 = br#"<html><body><p>Status: Stayed</p><script>window.__CF={r:'ccc'}</script></body></html>"#;
        assert_eq!(strip_html_scripts(page_v1a), strip_html_scripts(page_v1b));
        assert_ne!(strip_html_scripts(page_v1a), strip_html_scripts(page_v2));

        // Referrer validation in `http/governing` envelope (valid accepted, bad hex rejected).
        let ok_env = br#"{"source_url":"https://www.cftc.gov/filings/ptc/ex.xlsx","status":200,"sha256_hex":"0000000000000000000000000000000000000000000000000000000000000001","body_len":42,"referred_by_url":"https://www.cftc.gov/IndustryOversight/IndustryFilings/TradingOrganizationProducts/69864","referred_by_sha256_hex":"0000000000000000000000000000000000000000000000000000000000000002"}"#;
        assert_eq!(
            decode_governing_envelope("issuer", "http/governing", ok_env)
                .expect("valid referrer")
                .len(),
            1
        );
        let bad_env = br#"{"source_url":"https://www.cftc.gov/filings/ptc/ex.xlsx","status":200,"sha256_hex":"0000000000000000000000000000000000000000000000000000000000000001","body_len":42,"referred_by_sha256_hex":"not-hex"}"#;
        assert!(decode_governing_envelope("issuer", "http/governing", bad_env).is_err());
    }

    use serde_json::json;

    fn governing_header() -> Value {
        json!({
            "source_url": "https://issuer.example/rules",
            "final_url": "https://archive.example/rules.pdf",
            "status": 200,
            "sha256_hex": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "body_len": 3,
            "etag": "v2",
            "published_unix_ns": 1000,
            "effective_unix_ns": 2000,
            "supersedes_sha256_hex": "07".repeat(32),
            "content_type": "text/plain"
        })
    }

    fn decode_header(header: &Value) -> Result<Vec<Event>, DecodeError> {
        crate::declared_frame(
            "issuer",
            "http/governing",
            "",
            0,
            &serde_json::to_vec(header).expect("governing header JSON"),
        )
    }

    #[test]
    fn compact_and_legacy_governing_records_preserve_one_source_revision() {
        let mut header = governing_header();
        let mut expected = vec![Event::SourceServed {
            source: Source::of(Scoped::of(b"url", b"https://issuer.example/rules")),
            digest: view::source::sha256_digest(b"abc"),
            version_tag: Some("v2".to_owned()),
            published_at: Some(unix_nanos_instant("issuer", 1000)),
            effective_at: Some(unix_nanos_instant("issuer", 2000)),
            supersedes: Some(Digest::from_bytes(&[7; 32]).expect("previous digest")),
            content_type: Some("text/plain".to_owned()),
            body: None,
            body_len: Some(3),
            body_stored: false,
        }];
        assert!(decode_header(&header).expect("compact header") == expected);

        header["body_b64"] = json!("YWJj");
        let [Event::SourceServed { body, .. }] = expected.as_mut_slice() else {
            panic!("expected one source revision");
        };
        *body = Some(b"abc".to_vec());
        assert!(decode_header(&header).expect("verified inline bytes") == expected);

        header
            .as_object_mut()
            .expect("header object")
            .remove("body_len");
        assert!(decode_header(&header).expect("legacy record without length") == expected);
    }

    #[test]
    fn governing_records_reject_corrupt_inline_bytes_and_invalid_lengths() {
        let mut corrupt = governing_header();
        corrupt["body_b64"] = json!("YWJk");
        let mut wrong_length = governing_header();
        wrong_length["body_b64"] = json!("YWJj");
        wrong_length["body_len"] = json!(4);
        let mut missing_length = governing_header();
        missing_length
            .as_object_mut()
            .expect("header object")
            .remove("body_len");
        let mut invalid_length = governing_header();
        invalid_length["body_len"] = Value::Null;
        let mut invalid_inline = governing_header();
        invalid_inline["body_b64"] = Value::Null;

        for (header, detail) in [
            (
                corrupt,
                "governing body SHA-256 mismatch against declared sha256_hex",
            ),
            (
                wrong_length,
                "governing body length mismatch against declared body_len",
            ),
            (missing_length, "governing missing body_len"),
            (invalid_length, "governing body_len must be a u64"),
            (invalid_inline, "governing body_b64 must be a string"),
        ] {
            let Err(error) = decode_header(&header) else {
                panic!("invalid governing record must fail: {detail}");
            };
            assert_eq!(error.detail, detail);
        }
    }
}
