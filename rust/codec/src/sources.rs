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
    let body_b64 = val
        .get("body_b64")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(origin, channel, "governing missing body_b64"))?;
    let body = decode_base64(origin, channel, body_b64)?;
    let actual_sha = sha256_bytes(&body);
    if actual_sha != expected_sha {
        return Err(DecodeError::new(
            origin,
            channel,
            "governing body SHA-256 mismatch against declared sha256_hex",
        ));
    }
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
    let supersedes = match val.get("supersedes_sha256_hex").and_then(Value::as_str) {
        Some(hex) if !hex.is_empty() => {
            let bytes = parse_hex_32(origin, channel, hex)?;
            Some(
                Digest::from_bytes(&bytes)
                    .ok_or_else(|| DecodeError::new(origin, channel, "invalid supersedes digest"))?,
            )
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
        body: Some(body),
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

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut state: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    let bit_len = u64::try_from(data.len())
        .expect("body fits u64")
        .wrapping_mul(8);
    padded.extend_from_slice(&bit_len.to_be_bytes());
    let mut pos = 0;
    while pos < padded.len() {
        let block = &padded[pos..pos + 64];
        let mut w = [0u32; 64];
        for (i, slot) in w.iter_mut().take(16).enumerate() {
            *slot = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        let next = [a, b, c, d, e, f, g, h];
        for (s, n) in state.iter_mut().zip(next.iter()) {
            *s = s.wrapping_add(*n);
        }
        pos += 64;
    }
    let mut out = [0u8; 32];
    for (i, word) in state.iter().enumerate() {
        out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}
