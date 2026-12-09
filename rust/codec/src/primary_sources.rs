//! Primary-source and time-authority wire projections constructing [`exact::tree::Node`] directly
//! (one canonical tree representation across the desk).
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

use crate::tree::{
    http_response_node, member, node_num, node_text, parse_json_node, slice_datetime_fields,
    DateTimeGrammar, Node, SliceStep,
};
use crate::Refusal;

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

/// Project one raw 48-byte NTPv4 binary UDP datagram directly into a whole [`Node`].
pub fn project_ntp_v4_node(bytes: &[u8]) -> Result<Node, Refusal> {
    if bytes.len() < NTP_V4_HEADER_LEN {
        return Err(Refusal::Truncated {
            part: "ntp_v4_header",
            needed: NTP_V4_HEADER_LEN,
            actual: bytes.len(),
        });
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
                return Err(Refusal::Truncated {
                    part: "ntp_v4_header",
                    needed: NTP_V4_HEADER_LEN,
                    actual: bytes.len(),
                });
            }
        };

    Ok(Node::Object {
        members: vec![
            member(b"li", node_num(li)),
            member(b"version", node_num(version)),
            member(b"mode", node_num(mode)),
            member(b"stratum", node_num(stratum)),
            member(b"poll", node_num(i32::from(poll))),
            member(b"precision", node_num(i32::from(precision))),
            member(b"rootDelay", node_num(root_delay)),
            member(b"rootDispersion", node_num(root_dispersion)),
            member(b"refId", node_num(ref_id)),
            member(b"referenceTs", node_num(reference_ts)),
            member(b"originTs", node_num(origin_ts)),
            member(b"receiveTs", node_num(receive_ts)),
            member(b"transmitTs", node_num(transmit_ts)),
        ],
    })
}

/// Project any JSON primary-source payload directly into a whole [`Node`].
pub fn project_json_source_node(bytes: &[u8]) -> Result<Node, Refusal> {
    parse_json_node(bytes)
}

/// The date-time strings the NWS API grammar's projection slices into verbatim calendar field
/// tokens (§3.3), each by its path from a body's root. This is their one statement: the row
/// compiler's copy (`apis` in `rows/sources/<origin>.json`) is held to it by `codec`'s catalog test.
pub const NWS_DATE_TIME_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[(
    &[SliceStep::Key(b"properties"), SliceStep::Key(b"timestamp")],
    DateTimeGrammar::Rfc3339,
)];

/// Project an NOAA NWS API body directly into a whole [`Node`], with [`NWS_DATE_TIME_PATHS`]
/// sliced.
pub fn project_nws_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, NWS_DATE_TIME_PATHS)?;
    Ok(node)
}

/// Project an arbitrary opaque primary-source document payload (PDF, HTML, binary, text) directly
/// into [`Node`] without imposing any format ceiling.
pub fn project_opaque_bytes_node(bytes: &[u8]) -> Node {
    let mut members = vec![member(b"byteLength", node_num(bytes.len()))];
    if let Ok(text) = std::str::from_utf8(bytes) {
        members.push(member(b"utf8Text", node_text(text.as_bytes())));
    }
    Node::Object { members }
}

/// Project an arbitrary HTTP primary-source document directly into [`Node`].
pub fn project_http_document_node(
    status: u16,
    headers: &[(String, String)],
    body_bytes: &[u8],
    body_sha256_hex: Option<&str>,
) -> Node {
    let mut body_members = vec![member(b"byteLength", node_num(body_bytes.len()))];
    if let Some(sha) = body_sha256_hex {
        body_members.push(member(b"sha256", node_text(sha.as_bytes())));
    }
    if let Ok(text) = std::str::from_utf8(body_bytes) {
        body_members.push(member(b"utf8Text", node_text(text.as_bytes())));
    }
    http_response_node(
        status,
        headers,
        Node::Object {
            members: body_members,
        },
    )
}
