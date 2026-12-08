//! Kalshi Predictions Simple Binary Encoding v1 session grammar (`kalshi.predictions.sbe.v1`).
//!
//! Per `docs.kalshi.com/websockets/binary-data.md`:
//! - Bytes `0..8`: little-endian `blockLength: u16`, `templateId: u16`, `schemaId: u16` (`1`),
//!   `version: u16` (`1`).
//! - Bytes `8..40`: common v1 delivery header `<QQqQ`: `sid: u64`, `seq: u64` (`0` when the channel
//!   does not assign a sequence), `sendingTsMs: i64`, `requestId: u64`.
//! - Control commands and acknowledgments travel as JSON text frames decoded by [`crate::kalshi_ws_v2`].

use crate::tree::{member, node_num, node_number_bytes, node_text, parse_json_node, Node};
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
        // Template 4 (Trade): offset 40 = countCenticount (i64), offset 48 = eventTsMs (i64).
        Template::Trade if block_len_usize >= 68 => {
            let event_ts_ms = read_i64_le(bytes, 48)?;
            Some(SourceInstant::UnixMillis(event_ts_ms))
        }
        // Template 33 (CfBenchmarksValue5Hz) & Template 34 (PythValue): offset 40 = sourceTsMs (i64).
        Template::CfBenchmarksValue5Hz | Template::PythValue if block_len_usize >= 57 => {
            let source_ts_ms = read_i64_le(bytes, 40)?;
            Some(SourceInstant::UnixMillis(source_ts_ms))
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

fn read_u32_le(bytes: &[u8], offset: usize, part: &'static str) -> Result<u32, Refusal> {
    let needed = offset.checked_add(4).ok_or_else(|| Refusal::BadFraming {
        part,
        detail: "offset overflow reading u32".to_owned(),
    })?;
    let slice = bytes.get(offset..needed).ok_or(Refusal::Truncated {
        part,
        needed,
        actual: bytes.len(),
    })?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| Refusal::Truncated {
        part,
        needed,
        actual: bytes.len(),
    })?;
    Ok(u32::from_le_bytes(arr))
}

fn read_sbe_var_str(bytes: &[u8], offset: usize) -> Result<(String, usize), Refusal> {
    let len_u32 = read_u32_le(bytes, offset, "sbe_var_str_len")?;
    let len = usize::try_from(len_u32).map_err(|_| Refusal::BadFraming {
        part: "sbe_var_str_len",
        detail: "length exceeds usize".to_owned(),
    })?;
    let start = offset + 4;
    let end = start.checked_add(len).ok_or_else(|| Refusal::BadFraming {
        part: "sbe_var_str_len",
        detail: "end offset overflow".to_owned(),
    })?;
    let Some(slice) = bytes.get(start..end) else {
        return Err(Refusal::Truncated {
            part: "sbe_var_str",
            needed: end,
            actual: bytes.len(),
        });
    };
    let s = std::str::from_utf8(slice).map_err(|_| Refusal::InvalidUtf8)?;
    Ok((s.to_owned(), end))
}

fn read_u8(bytes: &[u8], offset: usize, part: &'static str) -> Result<u8, Refusal> {
    bytes.get(offset).copied().ok_or(Refusal::Truncated {
        part,
        needed: offset + 1,
        actual: bytes.len(),
    })
}

fn read_uuid_str(bytes: &[u8], offset: usize, part: &'static str) -> Result<String, Refusal> {
    let end = offset.checked_add(16).ok_or_else(|| Refusal::BadFraming {
        part,
        detail: "offset overflow reading uuidBytes".to_owned(),
    })?;
    let slice = bytes.get(offset..end).ok_or(Refusal::Truncated {
        part,
        needed: end,
        actual: bytes.len(),
    })?;
    Ok(format!(
        "{:02x}{:02x}{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
        slice[0], slice[1], slice[2], slice[3],
        slice[4], slice[5],
        slice[6], slice[7],
        slice[8], slice[9],
        slice[10], slice[11], slice[12], slice[13], slice[14], slice[15],
    ))
}

/// Decode one SBE `indexNumber8` composite (`u8 kind` + `i64 mantissaOrBits`) per
/// `kalshi-predictions-sbe-v1.xml` into an exact decimal [`Node::Number`] token.
fn read_index_number8(bytes: &[u8], offset: usize, part: &'static str) -> Result<Node, Refusal> {
    let kind = read_u8(bytes, offset, part)?;
    match kind {
        0 => {
            let mantissa = read_i64_le(bytes, offset + 1)?;
            let wide = i128::from(mantissa);
            let neg = wide < 0;
            let abs = wide.unsigned_abs();
            let whole = abs / 100_000_000u128;
            let frac = abs % 100_000_000u128;
            let text = if neg {
                format!("-{whole}.{frac:08}")
            } else {
                format!("{whole}.{frac:08}")
            };
            Ok(node_number_bytes(text.as_bytes()))
        }
        1 => Ok(node_number_bytes(b"-0.00000000")),
        2 => {
            let raw_bits = read_u64_le(bytes, offset + 1)?;
            let val = f64::from_bits(raw_bits);
            if !val.is_finite() {
                return Err(Refusal::BadFraming {
                    part,
                    detail: "non-finite ExtendedFloat in SBE indexNumber8".to_owned(),
                });
            }
            let text = format!("{val:.8}");
            Ok(node_number_bytes(text.as_bytes()))
        }
        other => Err(Refusal::UnknownVariant {
            field: "sbe.indexNumberKind",
            value: other.to_string(),
        }),
    }
}

/// Decode one 29-byte SBE `indexAverageWindow` composite (`indexNumber8 value`, `u32 windowSize`,
/// `i64 windowStartTsMs`, `i64 windowEndTsExclusive`).
fn read_index_avg_window(bytes: &[u8], offset: usize, part: &'static str) -> Result<Node, Refusal> {
    let end = offset.checked_add(29).ok_or_else(|| Refusal::BadFraming {
        part,
        detail: "offset overflow reading indexAverageWindow".to_owned(),
    })?;
    if end > bytes.len() {
        return Err(Refusal::Truncated {
            part,
            needed: end,
            actual: bytes.len(),
        });
    }
    let value = read_index_number8(bytes, offset, part)?;
    let window_size = read_u32_le(bytes, offset + 9, part)?;
    let window_start = read_i64_le(bytes, offset + 13)?;
    let window_end = read_i64_le(bytes, offset + 21)?;
    Ok(Node::Object {
        members: vec![
            member(b"value", value),
            member(b"windowSize", node_num(window_size)),
            member(b"windowStartTsMs", node_num(window_start)),
            member(b"windowEndTsExclusive", node_num(window_end)),
        ],
    })
}

fn require_block_length(actual: u16, min: u16, part: &'static str) -> Result<(), Refusal> {
    if actual < min {
        return Err(Refusal::Truncated {
            part,
            needed: SBE_HEADER_LEN + usize::from(min),
            actual: SBE_HEADER_LEN + usize::from(actual),
        });
    }
    Ok(())
}

fn read_sbe_group_header(
    bytes: &[u8],
    offset: usize,
    part: &'static str,
) -> Result<(usize, usize, usize), Refusal> {
    let gbl = usize::from(read_u16_le(bytes, offset)?);
    let gcnt_u32 = read_u32_le(bytes, offset + 2, part)?;
    let gcnt = usize::try_from(gcnt_u32).map_err(|_| Refusal::BadFraming {
        part,
        detail: "group count exceeds usize".to_owned(),
    })?;
    let body_start = offset + 6;
    let total_bytes = gbl.checked_mul(gcnt).ok_or_else(|| Refusal::BadFraming {
        part,
        detail: "group body byte length overflow".to_owned(),
    })?;
    let body_end = body_start
        .checked_add(total_bytes)
        .ok_or_else(|| Refusal::BadFraming {
            part,
            detail: "group body end offset overflow".to_owned(),
        })?;
    if body_end > bytes.len() {
        return Err(Refusal::Truncated {
            part,
            needed: body_end,
            actual: bytes.len(),
        });
    }
    Ok((gbl, gcnt, body_end))
}

fn require_end_of_frame(off: usize, total: usize, part: &'static str) -> Result<(), Refusal> {
    if off != total {
        return Err(Refusal::BadFraming {
            part,
            detail: format!("trailing unconsumed bytes: consumed {off} of {total}"),
        });
    }
    Ok(())
}

/// Project one Kalshi Predictions SBE v1 binary frame directly into a whole [`exact::tree::Node`]
/// matching `kalshi-predictions-sbe-v1.xml` byte for byte, or return [`Refusal`] when malformed.
pub fn project_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let proj = decode(bytes)?;
    let mut members = vec![
        member(b"blockLength", node_num(proj.block_length)),
        member(b"templateId", node_num(proj.template.id())),
        member(b"schemaId", node_num(proj.schema_id)),
        member(b"version", node_num(proj.version)),
        member(b"sid", node_num(proj.sid)),
    ];
    if let Some(seq) = proj.seq {
        members.push(member(b"seq", node_num(seq)));
    }
    members.push(member(b"sendingTsMs", node_num(proj.sending_ts_ms)));
    if let Some(req_id) = proj.request_id {
        members.push(member(b"requestId", node_num(req_id)));
    }

    let mut off = SBE_HEADER_LEN + usize::from(proj.block_length);
    match proj.template {
        Template::OrderbookSnapshot => {
            // XML id=1, blockLength=57:
            //   40..48 clock: u64
            //   48     marketIdPresent: u8 (0|1)
            //   49..65 marketId: uuidBytes
            //   groups: yesLevels (gbl=10), noLevels (gbl=10); data: marketTicker
            require_block_length(proj.block_length, 57, "sbe_orderbook_snapshot_block")?;
            let clock = read_u64_le(bytes, 40)?;
            let market_id_present = read_u8(bytes, 48, "sbe_market_id_present")?;
            if market_id_present > 1 {
                return Err(Refusal::UnknownVariant {
                    field: "sbe.marketIdPresent",
                    value: market_id_present.to_string(),
                });
            }
            members.push(member(b"clock", node_num(clock)));
            members.push(member(b"marketIdPresent", node_num(market_id_present)));
            if market_id_present == 1 {
                let market_id = read_uuid_str(bytes, 49, "sbe_market_id")?;
                members.push(member(b"marketId", node_text(market_id.as_bytes())));
            }
            for gname in ["yesLevels", "noLevels"] {
                let (gbl, gcnt, end) = read_sbe_group_header(bytes, off, "sbe_group_header")?;
                let body_start = off + 6;
                let mut items = Vec::new();
                if gcnt > 0 && gbl < 10 {
                    return Err(Refusal::BadFraming {
                        part: "sbe_group_block_length",
                        detail: format!(
                            "{gname} blockLength {gbl} smaller than 10-byte level entry for {gcnt} entries"
                        ),
                    });
                }
                if gcnt > 0 {
                    items.reserve(gcnt);
                    for idx in 0..gcnt {
                        let base = body_start + idx * gbl;
                        let px_raw = read_u16_le(bytes, base)?;
                        let qty_raw = read_i64_le(bytes, base + 2)?;
                        items.push(Node::Object {
                            members: vec![
                                member(b"priceCenticents", node_num(px_raw)),
                                member(b"quantityCenticontracts", node_num(qty_raw)),
                            ],
                        });
                    }
                }
                members.push(member(gname.as_bytes(), Node::Array { items }));
                off = end;
            }
            let (ticker, next_off) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"marketTicker", node_text(ticker.as_bytes())));
            require_end_of_frame(next_off, bytes.len(), "sbe_orderbook_snapshot")?;
        }
        Template::OrderbookDelta => {
            // XML id=2, blockLength=75:
            //   40..48 clock: u64
            //   48..64 marketId: uuidBytes
            //   64..66 priceCenticents: u16
            //   66..74 deltaCenticontracts: i64
            //   74     side: u8 (1=Yes, 2=No)
            //   75..83 updatedTsMs: optionalInt64 (nullValue=i64::MIN)
            //   data: marketTicker
            require_block_length(proj.block_length, 75, "sbe_orderbook_delta_block")?;
            let clock = read_u64_le(bytes, 40)?;
            let market_id = read_uuid_str(bytes, 48, "sbe_market_id")?;
            let price_cc = read_u16_le(bytes, 64)?;
            let delta_cc = read_i64_le(bytes, 66)?;
            let side = read_u8(bytes, 74, "sbe_side")?;
            if side != 1 && side != 2 {
                return Err(Refusal::UnknownVariant {
                    field: "sbe.marketSide",
                    value: side.to_string(),
                });
            }
            let updated_ts_ms = read_i64_le(bytes, 75)?;
            members.push(member(b"clock", node_num(clock)));
            members.push(member(b"marketId", node_text(market_id.as_bytes())));
            members.push(member(b"priceCenticents", node_num(price_cc)));
            members.push(member(b"deltaCenticontracts", node_num(delta_cc)));
            members.push(member(b"side", node_num(side)));
            if updated_ts_ms != i64::MIN {
                members.push(member(b"updatedTsMs", node_num(updated_ts_ms)));
            }
            let (ticker, next_off) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"marketTicker", node_text(ticker.as_bytes())));
            require_end_of_frame(next_off, bytes.len(), "sbe_orderbook_delta")?;
        }
        Template::OrderbookDeltaUser => {
            // XML id=3, blockLength=83: same as id=2 + subaccount (optionalInt64 @83..91)
            // + data: marketTicker, clientOrderId
            require_block_length(proj.block_length, 83, "sbe_owner_orderbook_delta_block")?;
            let clock = read_u64_le(bytes, 40)?;
            let market_id = read_uuid_str(bytes, 48, "sbe_market_id")?;
            let price_cc = read_u16_le(bytes, 64)?;
            let delta_cc = read_i64_le(bytes, 66)?;
            let side = read_u8(bytes, 74, "sbe_side")?;
            if side != 1 && side != 2 {
                return Err(Refusal::UnknownVariant {
                    field: "sbe.marketSide",
                    value: side.to_string(),
                });
            }
            let updated_ts_ms = read_i64_le(bytes, 75)?;
            let subaccount = read_i64_le(bytes, 83)?;
            members.push(member(b"clock", node_num(clock)));
            members.push(member(b"marketId", node_text(market_id.as_bytes())));
            members.push(member(b"priceCenticents", node_num(price_cc)));
            members.push(member(b"deltaCenticontracts", node_num(delta_cc)));
            members.push(member(b"side", node_num(side)));
            if updated_ts_ms != i64::MIN {
                members.push(member(b"updatedTsMs", node_num(updated_ts_ms)));
            }
            if subaccount != i64::MIN {
                members.push(member(b"subaccount", node_num(subaccount)));
            }
            let (ticker, off1) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"marketTicker", node_text(ticker.as_bytes())));
            let (client_oid, off2) = read_sbe_var_str(bytes, off1)?;
            members.push(member(b"clientOrderId", node_text(client_oid.as_bytes())));
            require_end_of_frame(off2, bytes.len(), "sbe_owner_orderbook_delta")?;
        }
        Template::Trade => {
            // XML id=4, blockLength=68:
            //   40..48 countCenticount: i64
            //   48..56 eventTsMs: i64
            //   56..58 yesPriceCenticents: u16
            //   58     takerOutcomeSide: u8 (1=Yes, 2=No)
            //   59     isBlockTrade: u8 (0|1)
            //   60..76 tradeId: uuidBytes
            //   data: marketTicker
            require_block_length(proj.block_length, 68, "sbe_trade_block")?;
            let count_cc = read_i64_le(bytes, 40)?;
            let event_ts_ms = read_i64_le(bytes, 48)?;
            let yes_px_cc = read_u16_le(bytes, 56)?;
            let taker_side = read_u8(bytes, 58, "sbe_taker_outcome_side")?;
            if taker_side != 1 && taker_side != 2 {
                return Err(Refusal::UnknownVariant {
                    field: "sbe.marketSide",
                    value: taker_side.to_string(),
                });
            }
            let is_block_trade = read_u8(bytes, 59, "sbe_is_block_trade")?;
            if is_block_trade > 1 {
                return Err(Refusal::UnknownVariant {
                    field: "sbe.booleanValue",
                    value: is_block_trade.to_string(),
                });
            }
            let trade_id = read_uuid_str(bytes, 60, "sbe_trade_id")?;
            members.push(member(b"countCenticount", node_num(count_cc)));
            members.push(member(b"eventTsMs", node_num(event_ts_ms)));
            members.push(member(b"yesPriceCenticents", node_num(yes_px_cc)));
            members.push(member(b"takerOutcomeSide", node_num(taker_side)));
            members.push(member(b"isBlockTrade", node_num(is_block_trade)));
            members.push(member(b"tradeId", node_text(trade_id.as_bytes())));
            let (ticker, next_off) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"marketTicker", node_text(ticker.as_bytes())));
            require_end_of_frame(next_off, bytes.len(), "sbe_trade")?;
        }
        Template::CfBenchmarksValue => {
            // XML id=32, blockLength=78:
            //   40..48 receivedAtMs: i64
            //   48..57 valueUsd: indexNumber8
            //   57..86 avg60sData: indexAverageWindow (29 B)
            //   group: last60sWindowedAverage15min (gbl=29)
            //   data: indexId, rawData (embedded JSON)
            require_block_length(proj.block_length, 78, "sbe_cfb_1hz_block")?;
            let received_at_ms = read_i64_le(bytes, 40)?;
            let value_usd = read_index_number8(bytes, 48, "sbe_cfb_value_usd")?;
            let avg_60s = read_index_avg_window(bytes, 57, "sbe_cfb_avg60s")?;
            members.push(member(b"receivedAtMs", node_num(received_at_ms)));
            members.push(member(b"valueUsd", value_usd));
            members.push(member(b"avg60sData", avg_60s));
            let (gbl, gcnt, end) = read_sbe_group_header(bytes, off, "sbe_cfb_15m_group")?;
            if gcnt > 0 && gbl < 29 {
                return Err(Refusal::BadFraming {
                    part: "sbe_group_block_length",
                    detail: format!(
                        "last60sWindowedAverage15min blockLength {gbl} < 29 for {gcnt} entries"
                    ),
                });
            }
            let body_start = off + 6;
            let mut windows = Vec::with_capacity(gcnt);
            for idx in 0..gcnt {
                windows.push(read_index_avg_window(
                    bytes,
                    body_start + idx * gbl,
                    "sbe_cfb_15m_window",
                )?);
            }
            members.push(member(
                b"last60sWindowedAverage15min",
                Node::Array { items: windows },
            ));
            off = end;
            let (index_id, off1) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"indexId", node_text(index_id.as_bytes())));
            let (raw_data_str, off2) = read_sbe_var_str(bytes, off1)?;
            let raw_data_node = parse_json_node(raw_data_str.as_bytes())?;
            members.push(member(b"rawData", raw_data_node));
            require_end_of_frame(off2, bytes.len(), "sbe_cfb_1hz")?;
        }
        Template::CfBenchmarksValue5Hz => {
            // XML id=33, blockLength=57:
            //   40..48 sourceTsMs: i64
            //   48..56 receivedAtMs: i64
            //   56..65 valueUsd: indexNumber8
            //   data: indexId, rawData (embedded JSON)
            require_block_length(proj.block_length, 57, "sbe_cfb_5hz_block")?;
            let source_ts_ms = read_i64_le(bytes, 40)?;
            let received_at_ms = read_i64_le(bytes, 48)?;
            let value_usd = read_index_number8(bytes, 56, "sbe_cfb_5hz_value_usd")?;
            members.push(member(b"sourceTsMs", node_num(source_ts_ms)));
            members.push(member(b"receivedAtMs", node_num(received_at_ms)));
            members.push(member(b"valueUsd", value_usd));
            let (index_id, off1) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"indexId", node_text(index_id.as_bytes())));
            let (raw_data_str, off2) = read_sbe_var_str(bytes, off1)?;
            let raw_data_node = parse_json_node(raw_data_str.as_bytes())?;
            members.push(member(b"rawData", raw_data_node));
            require_end_of_frame(off2, bytes.len(), "sbe_cfb_5hz")?;
        }
        Template::PythValue => {
            // XML id=34, blockLength=57:
            //   40..48 sourceTsMs: i64
            //   48..56 receivedAtMs: i64
            //   56..65 valueUsd: indexNumber8
            //   data: underlyingTicker
            require_block_length(proj.block_length, 57, "sbe_pyth_fixed_block")?;
            let source_ts_ms = read_i64_le(bytes, 40)?;
            let received_at_ms = read_i64_le(bytes, 48)?;
            let value_usd = read_index_number8(bytes, 56, "sbe_pyth_value_usd")?;
            members.push(member(b"sourceTsMs", node_num(source_ts_ms)));
            members.push(member(b"receivedAtMs", node_num(received_at_ms)));
            members.push(member(b"valueUsd", value_usd));
            let (ticker, next_off) = read_sbe_var_str(bytes, off)?;
            members.push(member(b"underlyingTicker", node_text(ticker.as_bytes())));
            require_end_of_frame(next_off, bytes.len(), "sbe_pyth_value")?;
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

    Ok(Node::Object { members })
}
