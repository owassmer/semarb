//! Decoders for authoritative external primary sources (NTPv4 with RFC 5905 offset/uncertainty
//! bounds, immutable issuer governing-artifact captures, and official periodic releases).

use exact::name::{Party, Scoped, Source};
use exact::schema::Digest;
use serde_json::Value;
use view::Event;

use crate::num::unix_nanos_instant;
use crate::DecodeError;

const NTP_UNIX_OFFSET_SECS: u64 = 2_208_988_800;

/// Decode an inbound primary-source or issuer frame.
pub fn decode(origin: &str, channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    match origin {
        "cloudflare_ntp" => decode_ntp(origin, channel, payload),
        "issuer_document" => Ok(vec![view::RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"url", channel.as_bytes())),
            payload.to_vec(),
        )
        .into_event()]),
        "issuer" => decode_issuer(origin, channel, payload),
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

fn decode_issuer(origin: &str, channel: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    if channel == "http/governing" {
        return decode_governing_envelope(origin, channel, payload);
    }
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

fn decode_governing_envelope(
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
        decode(
            "issuer",
            "http/governing",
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
