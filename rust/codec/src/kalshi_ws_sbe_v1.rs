//! Kalshi Predictions Simple Binary Encoding v1 session grammar (`kalshi.predictions.sbe.v1`).
//!
//! Per `docs.kalshi.com/websockets/binary-data.md`:
//! - Bytes `0..8`: little-endian `blockLength: u16`, `templateId: u16`, `schemaId: u16` (`1`),
//!   `version: u16` (`1`).
//! - Bytes `8..40`: common v1 delivery header `<QQqQ`: `sid: u64`, `seq: u64` (`0` when the channel
//!   does not assign a sequence), `sendingTsMs: i64`, `requestId: u64`.
//! - Control commands and acknowledgments travel as JSON text frames decoded by [`crate::kalshi_ws_v2`].

use crate::tree::{member, node_num, node_refused, node_text, parse_json_node, Node};
use crate::{Refusal, SourceInstant};

/// WebSocket `Sec-WebSocket-Protocol` token and grammar identifier.
pub const GRAMMAR: &str = "kalshi.predictions.sbe.v1";

/// Fixed SBE message header length in bytes.
pub const SBE_HEADER_LEN: usize = 8;

/// Common v1 delivery fields length in bytes (`sid`, `seq`, `sendingTsMs`, `requestId`).
pub const DELIVERY_BLOCK_LEN: usize = 32;

/// Closed template enumeration for Kalshi Predictions SBE v1 (`schemaId = 1, version = 1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Template {
    OrderbookSnapshot,
    OrderbookDelta,
    OrderbookDeltaUser,
    Trade,
    Ticker,
    Fill,
    UserOrders,
    MarketPositions,
    OrderGroupUpdates,
    RfqCreated,
    RfqDeleted,
    QuoteCreated,
    QuoteAccepted,
    QuoteExecuted,
    RfqBatchCreated,
    RfqBatchDeleted,
    CommunicationsOther(u16),
    CfBenchmarksValue,
    CfBenchmarksValue5Hz,
    PythValue,
}

impl Template {
    fn from_id(id: u16) -> Result<Self, Refusal> {
        match id {
            1 => Ok(Template::OrderbookSnapshot),
            2 => Ok(Template::OrderbookDelta),
            3 => Ok(Template::OrderbookDeltaUser),
            4 => Ok(Template::Trade),
            5 => Ok(Template::Ticker),
            6 => Ok(Template::Fill),
            7 => Ok(Template::UserOrders),
            8 => Ok(Template::MarketPositions),
            9 => Ok(Template::OrderGroupUpdates),
            16 => Ok(Template::RfqCreated),
            17 => Ok(Template::RfqDeleted),
            18 => Ok(Template::QuoteCreated),
            19 => Ok(Template::QuoteAccepted),
            20 => Ok(Template::QuoteExecuted),
            21 => Ok(Template::RfqBatchCreated),
            22 => Ok(Template::RfqBatchDeleted),
            23..=27 => Ok(Template::CommunicationsOther(id)),
            32 => Ok(Template::CfBenchmarksValue),
            33 => Ok(Template::CfBenchmarksValue5Hz),
            34 => Ok(Template::PythValue),
            other => Err(Refusal::UnknownVariant {
                field: "sbe.templateId",
                value: other.to_string(),
            }),
        }
    }

    pub fn id(self) -> u16 {
        match self {
            Template::OrderbookSnapshot => 1,
            Template::OrderbookDelta => 2,
            Template::OrderbookDeltaUser => 3,
            Template::Trade => 4,
            Template::Ticker => 5,
            Template::Fill => 6,
            Template::UserOrders => 7,
            Template::MarketPositions => 8,
            Template::OrderGroupUpdates => 9,
            Template::RfqCreated => 16,
            Template::RfqDeleted => 17,
            Template::QuoteCreated => 18,
            Template::QuoteAccepted => 19,
            Template::QuoteExecuted => 20,
            Template::RfqBatchCreated => 21,
            Template::RfqBatchDeleted => 22,
            Template::CommunicationsOther(id) => id,
            Template::CfBenchmarksValue => 32,
            Template::CfBenchmarksValue5Hz => 33,
            Template::PythValue => 34,
        }
    }
}

/// Decoded wire projection of one Kalshi Predictions SBE v1 binary frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    pub block_length: u16,
    pub template: Template,
    pub schema_id: u16,
    pub version: u16,
    pub sid: u64,
    /// Raw wire sequence field (`0` indicates an unsequenced channel in SBE v1).
    pub raw_seq: u64,
    /// Non-zero sequence number when the channel sequences its stream.
    pub seq: Option<u64>,
    pub sending_ts_ms: i64,
    /// Non-zero request correlation ID when present.
    pub request_id: Option<u64>,
    /// Template-specific source instant where carried in the fixed block.
    pub source_instant: Option<SourceInstant>,
}

fn read_u16_le(bytes: &[u8], offset: usize) -> Result<u16, Refusal> {
    let slice = bytes.get(offset..offset + 2).ok_or(Refusal::Truncated {
        part: "sbe_u16",
        needed: offset + 2,
        actual: bytes.len(),
    })?;
    let arr: [u8; 2] = slice.try_into().map_err(|_| Refusal::Truncated {
        part: "sbe_u16",
        needed: offset + 2,
        actual: bytes.len(),
    })?;
    Ok(u16::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, Refusal> {
    let slice = bytes.get(offset..offset + 8).ok_or(Refusal::Truncated {
        part: "sbe_u64",
        needed: offset + 8,
        actual: bytes.len(),
    })?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| Refusal::Truncated {
        part: "sbe_u64",
        needed: offset + 8,
        actual: bytes.len(),
    })?;
    Ok(u64::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], offset: usize) -> Result<i64, Refusal> {
    let slice = bytes.get(offset..offset + 8).ok_or(Refusal::Truncated {
        part: "sbe_i64",
        needed: offset + 8,
        actual: bytes.len(),
    })?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| Refusal::Truncated {
        part: "sbe_i64",
        needed: offset + 8,
        actual: bytes.len(),
    })?;
    Ok(i64::from_le_bytes(arr))
}

/// Strictly decode one Kalshi Predictions SBE v1 binary WebSocket frame.
pub fn decode(bytes: &[u8]) -> Result<Projection, Refusal> {
    if bytes.len() < SBE_HEADER_LEN {
        return Err(Refusal::Truncated {
            part: "sbe_header",
            needed: SBE_HEADER_LEN,
            actual: bytes.len(),
        });
    }
    let block_length = read_u16_le(bytes, 0)?;
    let template_id = read_u16_le(bytes, 2)?;
    let schema_id = read_u16_le(bytes, 4)?;
    let version = read_u16_le(bytes, 6)?;

    if schema_id != 1 || version != 1 {
        return Err(Refusal::BadFraming {
            part: "sbe_header",
            detail: format!(
                "expected schemaId=1 version=1, got schemaId={schema_id} version={version}"
            ),
        });
    }
    let template = Template::from_id(template_id)?;
    let block_len_usize = usize::from(block_length);
    if block_len_usize < DELIVERY_BLOCK_LEN {
        return Err(Refusal::BadFraming {
            part: "sbe_block_length",
            detail: format!(
                "blockLength {block_length} smaller than {DELIVERY_BLOCK_LEN}-byte v1 delivery header"
            ),
        });
    }
    let min_total = SBE_HEADER_LEN + block_len_usize;
    if bytes.len() < min_total {
        return Err(Refusal::Truncated {
            part: "sbe_fixed_block",
            needed: min_total,
            actual: bytes.len(),
        });
    }

    let sid = read_u64_le(bytes, 8)?;
    let raw_seq = read_u64_le(bytes, 16)?;
    let sending_ts_ms = read_i64_le(bytes, 24)?;
    let raw_req_id = read_u64_le(bytes, 32)?;

    let source_instant = match template {
        // Template 4 (Trade): offset 40 = count (i64), offset 48 = eventTsMs (i64).
        Template::Trade if block_len_usize >= 68 => {
            let event_ts_ms = read_i64_le(bytes, 48)?;
            Some(SourceInstant::UnixMillis(event_ts_ms))
        }
        Template::OrderbookSnapshot
        | Template::OrderbookDelta
        | Template::OrderbookDeltaUser
        | Template::Trade
        | Template::Ticker
        | Template::Fill
        | Template::UserOrders
        | Template::MarketPositions
        | Template::OrderGroupUpdates
        | Template::RfqCreated
        | Template::RfqDeleted
        | Template::QuoteCreated
        | Template::QuoteAccepted
        | Template::QuoteExecuted
        | Template::RfqBatchCreated
        | Template::RfqBatchDeleted
        | Template::CommunicationsOther(_)
        | Template::CfBenchmarksValue
        | Template::CfBenchmarksValue5Hz
        | Template::PythValue => Some(SourceInstant::UnixMillis(sending_ts_ms)),
    };

    Ok(Projection {
        block_length,
        template,
        schema_id,
        version,
        sid,
        raw_seq,
        seq: if raw_seq == 0 { None } else { Some(raw_seq) },
        sending_ts_ms,
        request_id: if raw_req_id == 0 {
            None
        } else {
            Some(raw_req_id)
        },
        source_instant,
    })
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice = bytes.get(offset..offset + 4)?;
    let arr: [u8; 4] = match slice.try_into() {
        Ok(a) => a,
        Err(_) => return None,
    };
    Some(u32::from_le_bytes(arr))
}

fn read_sbe_var_str(bytes: &[u8], offset: usize) -> Result<(String, usize), String> {
    let len_u32 = match read_u32_le(bytes, offset) {
        Some(v) => v,
        None => return Err(format!("sbe_var_str_len_truncated_at_{offset}")),
    };
    let len = match usize::try_from(len_u32) {
        Ok(v) => v,
        Err(_) => return Err("sbe_var_str_len_overflow".to_owned()),
    };
    let start = offset + 4;
    let end = match start.checked_add(len) {
        Some(v) => v,
        None => return Err("sbe_var_str_end_overflow".to_owned()),
    };
    let slice = match bytes.get(start..end) {
        Some(s) => s,
        None => {
            return Err(format!(
                "sbe_var_str_truncated:needed_{end}_actual_{}",
                bytes.len()
            ))
        }
    };
    match std::str::from_utf8(slice) {
        Ok(s) => Ok((s.to_owned(), end)),
        Err(_) => Err(format!("sbe_var_str_invalid_utf8_at_{start}")),
    }
}

/// Project one Kalshi Predictions SBE v1 binary frame directly into [`exact::tree::Node`].
///
/// Header, delivery fields, repeating groups (`yes_levels`/`no_levels`), variable-length strings
/// (`market_ticker`, `index_name`, embedded JSON), and Template 34 (`PythValue`) fixed-block
/// timestamps/values (`rawPrice`, `sourceTsMs`, `publishTsMs`) are decoded directly from raw bytes;
/// corrupt trailing subtrees emit [`Node::Refused`] while the header stands.
pub fn project_node(bytes: &[u8]) -> Node {
    let proj = match decode(bytes) {
        Ok(p) => p,
        Err(refusal) => return node_refused(refusal.to_string().as_bytes()),
    };
    let mut members = vec![
        member(b"blockLength", node_num(proj.block_length)),
        member(b"templateId", node_num(proj.template.id())),
        member(b"schemaId", node_num(proj.schema_id)),
        member(b"version", node_num(proj.version)),
        member(b"sid", node_num(proj.sid)),
        member(b"seq", node_num(proj.raw_seq)),
        member(b"sendingTsMs", node_num(proj.sending_ts_ms)),
        member(b"raw_len", node_num(bytes.len())),
    ];
    if let Some(req_id) = proj.request_id {
        members.push(member(b"requestId", node_num(req_id)));
    }

    let mut off = SBE_HEADER_LEN + usize::from(proj.block_length);
    match proj.template {
        Template::OrderbookSnapshot => {
            let mut groups_ok = true;
            for gname in ["yes_levels", "no_levels"] {
                let gbl = match read_u16_le(bytes, off) {
                    Ok(v) => usize::from(v),
                    Err(e) => {
                        members.push(member(
                            gname.as_bytes(),
                            node_refused(e.to_string().as_bytes()),
                        ));
                        groups_ok = false;
                        break;
                    }
                };
                let gcnt = match read_u32_le(bytes, off + 2) {
                    Some(v) => match usize::try_from(v) {
                        Ok(n) => n,
                        Err(_) => {
                            members.push(member(
                                gname.as_bytes(),
                                node_refused(b"sbe_group_count_overflow"),
                            ));
                            groups_ok = false;
                            break;
                        }
                    },
                    None => {
                        let r = format!("sbe_group_header_truncated_at_{off}");
                        members.push(member(gname.as_bytes(), node_refused(r.as_bytes())));
                        groups_ok = false;
                        break;
                    }
                };
                off += 6;
                let total_group_bytes = match gbl.checked_mul(gcnt) {
                    Some(n) => n,
                    None => {
                        members.push(member(
                            gname.as_bytes(),
                            node_refused(b"sbe_group_size_overflow"),
                        ));
                        groups_ok = false;
                        break;
                    }
                };
                let end = match off.checked_add(total_group_bytes) {
                    Some(e) if e <= bytes.len() => e,
                    Some(_) | None => {
                        let r = format!("sbe_group_body_truncated:{gname}");
                        members.push(member(gname.as_bytes(), node_refused(r.as_bytes())));
                        groups_ok = false;
                        break;
                    }
                };
                let mut items = Vec::new();
                if gbl >= 10 {
                    items.reserve(gcnt);
                    for idx in 0..gcnt {
                        let base = off + idx * gbl;
                        match (read_u16_le(bytes, base), read_u64_le(bytes, base + 2)) {
                            (Ok(px_raw), Ok(qty_raw)) => {
                                items.push(Node::Array {
                                    items: vec![node_num(px_raw), node_num(qty_raw)],
                                });
                            }
                            (Err(e), _) | (_, Err(e)) => {
                                items.push(node_refused(e.to_string().as_bytes()));
                            }
                        }
                    }
                }
                members.push(member(gname.as_bytes(), Node::Array { items }));
                off = end;
            }
            if groups_ok && off < bytes.len() {
                let ticker_node = match read_sbe_var_str(bytes, off) {
                    Ok((ticker, _)) => node_text(ticker.as_bytes()),
                    Err(reason) => node_refused(reason.as_bytes()),
                };
                members.push(member(b"market_ticker", ticker_node));
            }
        }
        Template::OrderbookDelta | Template::OrderbookDeltaUser | Template::Trade => {
            if let Some(SourceInstant::UnixMillis(ts)) = proj.source_instant {
                members.push(member(b"sourceTsMs", node_num(ts)));
            }
            if off < bytes.len() {
                let ticker_node = match read_sbe_var_str(bytes, off) {
                    Ok((ticker, _)) => node_text(ticker.as_bytes()),
                    Err(reason) => node_refused(reason.as_bytes()),
                };
                members.push(member(b"market_ticker", ticker_node));
            }
        }
        Template::CfBenchmarksValue | Template::CfBenchmarksValue5Hz => {
            if off < bytes.len() {
                match read_sbe_var_str(bytes, off) {
                    Ok((index_name, next_off)) => {
                        members.push(member(b"index_name", node_text(index_name.as_bytes())));
                        if next_off < bytes.len() {
                            let payload_node = match read_sbe_var_str(bytes, next_off) {
                                Ok((json_text, _)) => parse_json_node(json_text.as_bytes()),
                                Err(reason) => node_refused(reason.as_bytes()),
                            };
                            members.push(member(b"payload", payload_node));
                        }
                    }
                    Err(reason) => {
                        members.push(member(b"index_name", node_refused(reason.as_bytes())));
                    }
                }
            }
        }
        Template::PythValue => {
            // Fixed block offsets 40..64: i64 rawPrice, i64 sourceTsMs, i64 publishTsMs.
            if bytes.len() >= 64 {
                if let (Ok(raw_px), Ok(src_ts), Ok(pub_ts)) = (
                    read_i64_le(bytes, 40),
                    read_i64_le(bytes, 48),
                    read_i64_le(bytes, 56),
                ) {
                    members.push(member(b"rawPrice", node_num(raw_px)));
                    members.push(member(b"sourceTsMs", node_num(src_ts)));
                    members.push(member(b"publishTsMs", node_num(pub_ts)));
                }
            }
            if off < bytes.len() {
                let sym_node = match read_sbe_var_str(bytes, off) {
                    Ok((symbol, _)) => node_text(symbol.as_bytes()),
                    Err(reason) => node_refused(reason.as_bytes()),
                };
                members.push(member(b"symbol", sym_node));
            }
        }
        Template::Ticker
        | Template::Fill
        | Template::UserOrders
        | Template::MarketPositions
        | Template::OrderGroupUpdates
        | Template::RfqCreated
        | Template::RfqDeleted
        | Template::QuoteCreated
        | Template::QuoteAccepted
        | Template::QuoteExecuted
        | Template::RfqBatchCreated
        | Template::RfqBatchDeleted
        | Template::CommunicationsOther(_) => {}
    }

    Node::Object { members }
}
