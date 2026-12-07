//! Primary-source and time-authority wire projections streaming directly into [`exact::tree::Builder`]
//! (one canonical [`exact::tree::Tree`] representation across the desk).
//!
//! Covers every direct primary-source protocol currently wired alongside arbitrary opaque
//! HTTP primary-source documents (no arbitrary RFC ceiling):
//! - `ntp/v4`: 48-byte binary NTPv4 UDP server datagram
//! - `bison/reply`: tape-recorded typed decision-model judgment reply
//! - `nws/api`: NOAA National Weather Service API JSON
//! - `sec/edgar`: SEC EDGAR XBRL company concept / submissions JSON
//! - `bls/api_v2`: Bureau of Labor Statistics Public API v2 JSON
//! - `pyth/hermes`: Pyth Hermes v2 price feeds & updates JSON
//! - `chainlink/streams`: Chainlink Data Streams V3 verified reports JSON
//! - `http/document-sha256`: arbitrary primary-source HTTP response bytes (PDF, HTML, CSV, XML, etc.)

use crate::tree::{build_tree, http_response_into, parse_json_into, Builder, Tree};

pub const GRAMMAR_NTP_V4: &str = "ntp/v4";
pub const GRAMMAR_BISON_REPLY: &str = "bison/reply";
pub const GRAMMAR_NWS_API: &str = "nws/api";
pub const GRAMMAR_SEC_EDGAR: &str = "sec/edgar";
pub const GRAMMAR_BLS_API_V2: &str = "bls/api_v2";
pub const GRAMMAR_PYTH_HERMES: &str = "pyth/hermes";
pub const GRAMMAR_CHAINLINK_STREAMS: &str = "chainlink/streams";
pub const GRAMMAR_HTTP_DOCUMENT: &str = "http/document-sha256";

/// Fixed byte length of an RFC 5905 NTPv4 header datagram.
pub const NTP_V4_HEADER_LEN: usize = 48;

fn read_u32_be(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off + 4)?;
    let arr: [u8; 4] = match slice.try_into() {
        Ok(a) => a,
        Err(_) => return None,
    };
    Some(u32::from_be_bytes(arr))
}

fn read_i32_be(bytes: &[u8], off: usize) -> Option<i32> {
    let slice = bytes.get(off..off + 4)?;
    let arr: [u8; 4] = match slice.try_into() {
        Ok(a) => a,
        Err(_) => return None,
    };
    Some(i32::from_be_bytes(arr))
}

fn read_u64_be(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off + 8)?;
    let arr: [u8; 8] = match slice.try_into() {
        Ok(a) => a,
        Err(_) => return None,
    };
    Some(u64::from_be_bytes(arr))
}

fn emit_num(builder: &mut Builder, key: &[u8], val: impl ToString) {
    builder.key(key);
    let s = val.to_string();
    builder.number(s.as_bytes());
}

/// Stream one raw 48-byte NTPv4 binary UDP datagram directly into [`Builder`].
pub fn project_ntp_v4_into(bytes: &[u8], builder: &mut Builder) {
    if bytes.len() < NTP_V4_HEADER_LEN {
        let r = format!(
            "ntp_v4_truncated:needed_{NTP_V4_HEADER_LEN}_actual_{}",
            bytes.len()
        );
        builder.refused(r.as_bytes());
        return;
    }
    let first = bytes[0];
    let li = (first >> 6) & 0x03;
    let version = (first >> 3) & 0x07;
    let mode = first & 0x07;
    let stratum = bytes[1];
    let poll = i8::from_be_bytes([bytes[2]]);
    let precision = i8::from_be_bytes([bytes[3]]);

    let (root_delay, root_dispersion, ref_id, reference_ts, origin_ts, receive_ts, transmit_ts) =
        match (
            read_i32_be(bytes, 4),
            read_u32_be(bytes, 8),
            read_u32_be(bytes, 12),
            read_u64_be(bytes, 16),
            read_u64_be(bytes, 24),
            read_u64_be(bytes, 32),
            read_u64_be(bytes, 40),
        ) {
            (Some(a), Some(b), Some(c), Some(d), Some(e), Some(f), Some(g)) => {
                (a, b, c, d, e, f, g)
            }
            _ => {
                builder.refused(b"ntp_v4_header_truncated");
                return;
            }
        };

    builder.open_object();
    emit_num(builder, b"li", li);
    emit_num(builder, b"version", version);
    emit_num(builder, b"mode", mode);
    emit_num(builder, b"stratum", stratum);
    emit_num(builder, b"poll", i32::from(poll));
    emit_num(builder, b"precision", i32::from(precision));
    emit_num(builder, b"rootDelay", root_delay);
    emit_num(builder, b"rootDispersion", root_dispersion);
    emit_num(builder, b"refId", ref_id);
    emit_num(builder, b"referenceTs", reference_ts);
    emit_num(builder, b"originTs", origin_ts);
    emit_num(builder, b"receiveTs", receive_ts);
    emit_num(builder, b"transmitTs", transmit_ts);
    emit_num(builder, b"raw_len", bytes.len());
    builder.close();
}

/// Project one raw 48-byte NTPv4 binary UDP datagram directly into [`Tree`].
pub fn project_ntp_v4_tree(bytes: &[u8]) -> Tree {
    build_tree(|b| project_ntp_v4_into(bytes, b))
}

/// Stream any JSON primary-source payload directly into [`Builder`].
pub fn project_json_source_into(bytes: &[u8], builder: &mut Builder) {
    parse_json_into(bytes, builder);
}

/// Project any JSON primary-source payload directly into [`Tree`].
pub fn project_json_source_tree(bytes: &[u8]) -> Tree {
    build_tree(|b| parse_json_into(bytes, b))
}

/// Stream an arbitrary HTTP primary-source document (PDF, HTML, XML, CSV, plain text, binary)
/// directly into [`Builder`] without imposing any format restriction.
pub fn project_http_document_into(
    status: u16,
    headers: &[(String, String)],
    body_bytes: &[u8],
    body_sha256_hex: Option<&str>,
    builder: &mut Builder,
) {
    http_response_into(
        status,
        headers,
        |b| {
            b.open_object();
            emit_num(b, b"byteLength", body_bytes.len());
            if let Some(sha) = body_sha256_hex {
                b.key(b"sha256");
                b.text(sha.as_bytes());
            }
            if let Ok(text) = std::str::from_utf8(body_bytes) {
                b.key(b"utf8Text");
                b.text(text.as_bytes());
            }
            b.close();
        },
        builder,
    );
}

/// Stream an arbitrary opaque primary-source document payload (PDF, HTML, binary, text) directly
/// into [`Builder`] without imposing any format ceiling.
pub fn project_opaque_bytes_into(bytes: &[u8], builder: &mut Builder) {
    builder.open_object();
    emit_num(builder, b"byteLength", bytes.len());
    if let Ok(text) = std::str::from_utf8(bytes) {
        builder.key(b"utf8Text");
        builder.text(text.as_bytes());
    }
    builder.close();
}

/// Project an arbitrary HTTP primary-source document directly into [`Tree`].
pub fn project_http_document_tree(
    status: u16,
    headers: &[(String, String)],
    body_bytes: &[u8],
    body_sha256_hex: Option<&str>,
) -> Tree {
    build_tree(|b| project_http_document_into(status, headers, body_bytes, body_sha256_hex, b))
}
