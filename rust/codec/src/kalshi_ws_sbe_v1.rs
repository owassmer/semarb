//! Kalshi Predictions Simple Binary Encoding v1 session grammar (`kalshi.predictions.sbe.v1`).
//!
//! Per `docs.kalshi.com/websockets/binary-data.md`:
//! - Bytes `0..8`: little-endian `blockLength: u16`, `templateId: u16`, `schemaId: u16` (`1`),
//!   `version: u16` (`1`).
//! - Bytes `8..40`: common v1 delivery header `<QQqQ`: `sid: u64`, `seq: u64` (`0` when the channel
//!   does not assign a sequence), `sendingTsMs: i64`, `requestId: u64`.
//! - Control commands and acknowledgments travel as JSON text frames decoded by [`crate::kalshi_ws_v2`].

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
