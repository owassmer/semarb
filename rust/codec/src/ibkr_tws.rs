//! Interactive Brokers TWS API session grammar (`ibkr/tws-api`, `serverVersion` 100..187 text
//! and 226..228 native protobuf).
//!
//! Capture-only request grammar: provides strictly read-only observation/subscription request
//! forms (`Handshake`, `StartApi`, `ReqMarketDataType`, `ReqMktData` with
//! `regulatorySnapshot = false` fixed by type, `CancelMktData`, `ReqMktDepth`, `CancelMktDepth`,
//! `ReqContractData`, `CancelContractData`, `ReqSecDefOptParams`, `ReqCurrentTime`,
//! `ReqCurrentTimeInMillis`, `ReqPositions`, `CancelPositions`, `ReqAccountSummary`,
//! `CancelAccountSummary`, `ReqAccountData`, `ReqExecutions`, `ReqConfig`). Order submission and
//! what-if order previews have no constructor in this grammar.
//!
//! Inbound decoder handles:
//! - Handshake reply (`<server_version>\0<connection_time>\0`);
//! - Native protobuf frames (`v226..228`: `[u32_be wire_msg_id][protobuf]`, `wire_msg_id > 200`);
//! - Legacy NUL-delimited ASCII frames (`v100..187`).

use crate::{Refusal, SourceInstant, SubjectKey};

/// Grammar identifier for IBKR TWS API sessions.
pub const GRAMMAR: &str = "ibkr/tws-api";

/// Sentinel offset added to canonical message IDs for protobuf wire frames (`serverVersion >= 201`).
pub const PROTOBUF_MSG_ID_OFFSET: u32 = 200;

/// Documented hard cap on concurrent `reqMktDepth` subscriptions on a default 100-line account.
pub const MAX_CONCURRENT_DEPTH_SUBS: usize = 3;

/// Market data type codes (`reqMarketDataType` & `MarketDataType` msgId 58).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MarketDataType {
    Live,
    Frozen,
    Delayed,
    DelayedFrozen,
}

impl MarketDataType {
    pub fn as_i32(self) -> i32 {
        match self {
            MarketDataType::Live => 1,
            MarketDataType::Frozen => 2,
            MarketDataType::Delayed => 3,
            MarketDataType::DelayedFrozen => 4,
        }
    }

    pub fn from_i32(code: i32) -> Result<Self, Refusal> {
        match code {
            1 => Ok(MarketDataType::Live),
            2 => Ok(MarketDataType::Frozen),
            3 => Ok(MarketDataType::Delayed),
            4 => Ok(MarketDataType::DelayedFrozen),
            other => Err(Refusal::UnknownVariant {
                field: "marketDataType",
                value: other.to_string(),
            }),
        }
    }
}

/// Typed IBKR contract descriptor used in read-only market-data and contract-detail requests.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct ContractSpec {
    pub con_id: Option<i32>,
    pub symbol: Option<String>,
    pub sec_type: Option<String>,
    pub last_trade_date_or_contract_month: Option<String>,
    pub strike: Option<f64>,
    pub right: Option<String>,
    pub multiplier: Option<f64>,
    pub exchange: Option<String>,
    pub primary_exch: Option<String>,
    pub currency: Option<String>,
    pub local_symbol: Option<String>,
    pub trading_class: Option<String>,
    pub include_expired: bool,
}

/// Strictly read-only outbound TWS API request forms (zero order/what-if constructors).
#[derive(Debug, Clone, PartialEq)]
pub enum Request {
    StartApi {
        client_id: i32,
        optional_capabilities: String,
    },
    ReqMarketDataType {
        market_data_type: MarketDataType,
    },
    /// Always encodes `regulatorySnapshot = false` (non-chargeable read).
    ReqMktData {
        req_id: i32,
        contract: ContractSpec,
        generic_tick_list: String,
        snapshot: bool,
    },
    CancelMktData {
        req_id: i32,
    },
    ReqMktDepth {
        req_id: i32,
        contract: ContractSpec,
        num_rows: i32,
        is_smart_depth: bool,
    },
    CancelMktDepth {
        req_id: i32,
        is_smart_depth: bool,
    },
    ReqContractData {
        req_id: i32,
        contract: ContractSpec,
    },
    CancelContractData {
        req_id: i32,
    },
    ReqSecDefOptParams {
        req_id: i32,
        underlying_symbol: String,
        fut_fop_exchange: String,
        underlying_sec_type: String,
        underlying_con_id: i32,
    },
    ReqCurrentTime,
    ReqCurrentTimeInMillis,
    ReqPositions,
    CancelPositions,
    ReqAccountSummary {
        req_id: i32,
        group: String,
        tags: String,
    },
    CancelAccountSummary {
        req_id: i32,
    },
    ReqAccountData {
        subscribe: bool,
        acct_code: String,
    },
    ReqExecutions {
        req_id: i32,
        acct_code: Option<String>,
        symbol: Option<String>,
        sec_type: Option<String>,
        exchange: Option<String>,
    },
    /// Read Gateway configuration (`readOnlyApi`, `lockAndExit.autoLogoffTime`, etc., `v226+`).
    ReqConfig {
        req_id: i32,
    },
}

/// Encode the client opening handshake bytes: `b"API\0" + u32_be(len) + version_string`.
pub fn encode_handshake(
    min_version: u32,
    max_version: u32,
    pace_api: bool,
) -> Result<Vec<u8>, Refusal> {
    if min_version == 0 || min_version > max_version {
        return Err(Refusal::RequestBound {
            parameter: "tws_version_range",
            detail: format!("invalid version range {min_version}..{max_version}"),
        });
    }
    let ver = if pace_api {
        format!("v{min_version}..{max_version} +PACEAPI")
    } else {
        format!("v{min_version}..{max_version}")
    };
    let len = u32::try_from(ver.len()).map_err(|_| Refusal::RequestBound {
        parameter: "tws_version_range",
        detail: "version string exceeds u32 length".to_owned(),
    })?;
    let mut out = Vec::with_capacity(8 + ver.len());
    out.extend_from_slice(b"API\0");
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(ver.as_bytes());
    Ok(out)
}

// --- Minimal zero-unsafe protobuf wire encoder / decoder ------------------------------------------

fn pb_put_varint(out: &mut Vec<u8>, mut value: u64) {
    loop {
        let low = value.to_le_bytes()[0] & 0x7f;
        value >>= 7;
        if value == 0 {
            out.push(low);
            return;
        }
        out.push(low | 0x80);
    }
}

fn pb_put_tag(out: &mut Vec<u8>, field_number: u32, wire_type: u8) {
    let tag = (u64::from(field_number) << 3) | u64::from(wire_type);
    pb_put_varint(out, tag);
}

fn pb_i64_to_u64(v: i64) -> u64 {
    u64::from_le_bytes(v.to_le_bytes())
}

fn pb_u64_to_i64(v: u64) -> i64 {
    i64::from_le_bytes(v.to_le_bytes())
}

fn pb_put_int32(out: &mut Vec<u8>, field: u32, value: i32) {
    pb_put_tag(out, field, 0);
    pb_put_varint(out, pb_i64_to_u64(i64::from(value)));
}

fn pb_put_bool(out: &mut Vec<u8>, field: u32, value: bool) {
    pb_put_tag(out, field, 0);
    pb_put_varint(out, if value { 1 } else { 0 });
}

fn pb_put_double(out: &mut Vec<u8>, field: u32, value: f64) {
    pb_put_tag(out, field, 1);
    out.extend_from_slice(&value.to_le_bytes());
}

fn pb_put_bytes(out: &mut Vec<u8>, field: u32, bytes: &[u8]) {
    pb_put_tag(out, field, 2);
    let len = u64::try_from(bytes.len()).expect("slice length fits u64");
    pb_put_varint(out, len);
    out.extend_from_slice(bytes);
}

fn pb_put_str(out: &mut Vec<u8>, field: u32, text: &str) {
    pb_put_bytes(out, field, text.as_bytes());
}

fn encode_contract_proto(c: &ContractSpec) -> Vec<u8> {
    let mut buf = Vec::new();
    if let Some(id) = c.con_id {
        pb_put_int32(&mut buf, 1, id);
    }
    if let Some(ref s) = c.symbol {
        pb_put_str(&mut buf, 2, s);
    }
    if let Some(ref s) = c.sec_type {
        pb_put_str(&mut buf, 3, s);
    }
    if let Some(ref s) = c.last_trade_date_or_contract_month {
        pb_put_str(&mut buf, 4, s);
    }
    if let Some(strike) = c.strike {
        pb_put_double(&mut buf, 5, strike);
    }
    if let Some(ref s) = c.right {
        pb_put_str(&mut buf, 6, s);
    }
    if let Some(mult) = c.multiplier {
        pb_put_double(&mut buf, 7, mult);
    }
    if let Some(ref s) = c.exchange {
        pb_put_str(&mut buf, 8, s);
    }
    if let Some(ref s) = c.primary_exch {
        pb_put_str(&mut buf, 9, s);
    }
    if let Some(ref s) = c.currency {
        pb_put_str(&mut buf, 10, s);
    }
    if let Some(ref s) = c.local_symbol {
        pb_put_str(&mut buf, 11, s);
    }
    if let Some(ref s) = c.trading_class {
        pb_put_str(&mut buf, 12, s);
    }
    if c.include_expired {
        pb_put_bool(&mut buf, 18, true);
    }
    buf
}

fn validate_contract_target(c: &ContractSpec) -> Result<(), Refusal> {
    let has_id = c.con_id.is_some();
    let has_sym = match &c.symbol {
        Some(s) => !s.is_empty(),
        None => false,
    };
    let has_local = match &c.local_symbol {
        Some(s) => !s.is_empty(),
        None => false,
    };
    if !has_id && !has_sym && !has_local {
        return Err(Refusal::RequestBound {
            parameter: "contract",
            detail:
                "TWS rejects empty-symbol queries (Error 321); set con_id, symbol, or local_symbol"
                    .to_owned(),
        });
    }
    Ok(())
}

impl Request {
    /// Encode as a `v226..228` TWS message payload `[u32_be (canonical_id + 200)][protobuf_bytes]`
    /// (the unit handed directly to `wire::tws`, which frames it with its 4-byte outer length).
    pub fn to_v228_payload(&self) -> Result<Vec<u8>, Refusal> {
        let mut body = Vec::new();
        let canonical_id: u32 = match self {
            Request::StartApi {
                client_id,
                optional_capabilities,
            } => {
                pb_put_int32(&mut body, 1, *client_id);
                if !optional_capabilities.is_empty() {
                    pb_put_str(&mut body, 2, optional_capabilities);
                }
                71
            }
            Request::ReqMarketDataType { market_data_type } => {
                pb_put_int32(&mut body, 1, market_data_type.as_i32());
                59
            }
            Request::ReqMktData {
                req_id,
                contract,
                generic_tick_list,
                snapshot,
            } => {
                validate_contract_target(contract)?;
                pb_put_int32(&mut body, 1, *req_id);
                let cbytes = encode_contract_proto(contract);
                pb_put_bytes(&mut body, 2, &cbytes);
                if !generic_tick_list.is_empty() {
                    pb_put_str(&mut body, 3, generic_tick_list);
                }
                if *snapshot {
                    pb_put_bool(&mut body, 4, true);
                }
                // Field 5 (`regulatorySnapshot`) is intentionally omitted/false (non-chargeable).
                1
            }
            Request::CancelMktData { req_id } => {
                pb_put_int32(&mut body, 1, *req_id);
                2
            }
            Request::ReqMktDepth {
                req_id,
                contract,
                num_rows,
                is_smart_depth,
            } => {
                validate_contract_target(contract)?;
                if *num_rows <= 0 {
                    return Err(Refusal::RequestBound {
                        parameter: "num_rows",
                        detail: format!("num_rows must be > 0, got {num_rows}"),
                    });
                }
                pb_put_int32(&mut body, 1, *req_id);
                let cbytes = encode_contract_proto(contract);
                pb_put_bytes(&mut body, 2, &cbytes);
                pb_put_int32(&mut body, 3, *num_rows);
                if *is_smart_depth {
                    pb_put_bool(&mut body, 4, true);
                }
                10
            }
            Request::CancelMktDepth {
                req_id,
                is_smart_depth,
            } => {
                pb_put_int32(&mut body, 1, *req_id);
                if *is_smart_depth {
                    pb_put_bool(&mut body, 2, true);
                }
                11
            }
            Request::ReqContractData { req_id, contract } => {
                validate_contract_target(contract)?;
                pb_put_int32(&mut body, 1, *req_id);
                let cbytes = encode_contract_proto(contract);
                pb_put_bytes(&mut body, 2, &cbytes);
                9
            }
            Request::CancelContractData { req_id } => {
                pb_put_int32(&mut body, 1, *req_id);
                106
            }
            Request::ReqSecDefOptParams {
                req_id,
                underlying_symbol,
                fut_fop_exchange,
                underlying_sec_type,
                underlying_con_id,
            } => {
                if underlying_symbol.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "underlying_symbol",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                pb_put_int32(&mut body, 1, *req_id);
                pb_put_str(&mut body, 2, underlying_symbol);
                if !fut_fop_exchange.is_empty() {
                    pb_put_str(&mut body, 3, fut_fop_exchange);
                }
                pb_put_str(&mut body, 4, underlying_sec_type);
                pb_put_int32(&mut body, 5, *underlying_con_id);
                78
            }
            Request::ReqCurrentTime => 49,
            Request::ReqCurrentTimeInMillis => 105,
            Request::ReqPositions => 61,
            Request::CancelPositions => 64,
            Request::ReqAccountSummary {
                req_id,
                group,
                tags,
            } => {
                pb_put_int32(&mut body, 1, *req_id);
                pb_put_str(&mut body, 2, group);
                pb_put_str(&mut body, 3, tags);
                62
            }
            Request::CancelAccountSummary { req_id } => {
                pb_put_int32(&mut body, 1, *req_id);
                63
            }
            Request::ReqAccountData {
                subscribe,
                acct_code,
            } => {
                pb_put_bool(&mut body, 1, *subscribe);
                if !acct_code.is_empty() {
                    pb_put_str(&mut body, 2, acct_code);
                }
                6
            }
            Request::ReqExecutions {
                req_id,
                acct_code,
                symbol,
                sec_type,
                exchange,
            } => {
                pb_put_int32(&mut body, 1, *req_id);
                let mut filt = Vec::new();
                if let Some(ref a) = acct_code {
                    pb_put_str(&mut filt, 2, a);
                }
                if let Some(ref s) = symbol {
                    pb_put_str(&mut filt, 4, s);
                }
                if let Some(ref t) = sec_type {
                    pb_put_str(&mut filt, 5, t);
                }
                if let Some(ref e) = exchange {
                    pb_put_str(&mut filt, 6, e);
                }
                if !filt.is_empty() {
                    pb_put_bytes(&mut body, 2, &filt);
                }
                7
            }
            Request::ReqConfig { req_id } => {
                pb_put_int32(&mut body, 1, *req_id);
                108
            }
        };

        let wire_id = canonical_id + PROTOBUF_MSG_ID_OFFSET;
        let mut payload = Vec::with_capacity(4 + body.len());
        payload.extend_from_slice(&wire_id.to_be_bytes());
        payload.extend_from_slice(&body);
        Ok(payload)
    }
}

struct PbReader<'a> {
    bytes: &'a [u8],
}

enum PbValue<'a> {
    Varint(u64),
    Fixed64,
    Bytes(&'a [u8]),
    Fixed32,
}

impl<'a> PbReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        PbReader { bytes }
    }

    fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    fn read_varint(&mut self) -> Result<u64, Refusal> {
        let mut out = 0u64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let (first, rest) = self.bytes.split_first().ok_or(Refusal::Truncated {
                part: "protobuf_varint",
                needed: 1,
                actual: 0,
            })?;
            self.bytes = rest;
            let low = u64::from(*first & 0x7f);
            if shift == 63 && low > 1 {
                return Err(Refusal::BadFraming {
                    part: "protobuf_varint",
                    detail: "varint overflows u64".to_owned(),
                });
            }
            out |= low << shift;
            if *first & 0x80 == 0 {
                return Ok(out);
            }
            shift += 7;
        }
        Err(Refusal::BadFraming {
            part: "protobuf_varint",
            detail: "varint exceeded 10 bytes".to_owned(),
        })
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], Refusal> {
        if len > self.bytes.len() {
            return Err(Refusal::Truncated {
                part: "protobuf_bytes",
                needed: len,
                actual: self.bytes.len(),
            });
        }
        let (head, tail) = self.bytes.split_at(len);
        self.bytes = tail;
        Ok(head)
    }

    fn next_field(&mut self) -> Result<Option<(u32, PbValue<'a>)>, Refusal> {
        if self.is_empty() {
            return Ok(None);
        }
        let tag = self.read_varint()?;
        let wire_type = tag & 0x07;
        let field_num = u32::try_from(tag >> 3).map_err(|_| Refusal::BadFraming {
            part: "protobuf_tag",
            detail: "field number exceeds u32".to_owned(),
        })?;
        if field_num == 0 {
            return Err(Refusal::BadFraming {
                part: "protobuf_tag",
                detail: "field number 0 is invalid".to_owned(),
            });
        }
        let val = match wire_type {
            0 => PbValue::Varint(self.read_varint()?),
            1 => {
                let _raw = self.take(8)?;
                PbValue::Fixed64
            }
            2 => {
                let len_u64 = self.read_varint()?;
                let len = usize::try_from(len_u64).map_err(|_| Refusal::BadFraming {
                    part: "protobuf_len",
                    detail: "length exceeds platform usize".to_owned(),
                })?;
                PbValue::Bytes(self.take(len)?)
            }
            5 => {
                let _raw = self.take(4)?;
                PbValue::Fixed32
            }
            other => {
                return Err(Refusal::BadFraming {
                    part: "protobuf_wire_type",
                    detail: format!("unsupported wire type {other}"),
                });
            }
        };
        Ok(Some((field_num, val)))
    }
}

fn pb_as_i32(val: PbValue<'_>, field: &'static str) -> Result<i32, Refusal> {
    match val {
        PbValue::Varint(v) => {
            let signed = pb_u64_to_i64(v);
            i32::try_from(signed).map_err(|_| Refusal::BadFieldType {
                field,
                expected: "int32",
            })
        }
        PbValue::Fixed64 | PbValue::Bytes(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "varint int32",
        }),
    }
}

fn pb_as_i64(val: PbValue<'_>, field: &'static str) -> Result<i64, Refusal> {
    match val {
        PbValue::Varint(v) => Ok(pb_u64_to_i64(v)),
        PbValue::Fixed64 | PbValue::Bytes(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "varint int64",
        }),
    }
}

fn pb_as_bool(val: PbValue<'_>, field: &'static str) -> Result<bool, Refusal> {
    match val {
        PbValue::Varint(0) => Ok(false),
        PbValue::Varint(1) => Ok(true),
        PbValue::Varint(_) | PbValue::Fixed64 | PbValue::Bytes(_) | PbValue::Fixed32 => {
            Err(Refusal::BadFieldType {
                field,
                expected: "bool",
            })
        }
    }
}

fn pb_as_str<'a>(val: PbValue<'a>, field: &'static str) -> Result<&'a str, Refusal> {
    match val {
        PbValue::Bytes(raw) => std::str::from_utf8(raw).map_err(|_| Refusal::InvalidUtf8),
        PbValue::Varint(_) | PbValue::Fixed64 | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "utf8 string",
        }),
    }
}

/// Decoded server handshake reply (`<serverVersion>\0<connectionTime>\0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeReply {
    pub server_version: u32,
    pub connection_time: SourceInstant,
}

/// Decode the server's length-stripped handshake reply payload.
pub fn decode_handshake(payload: &[u8]) -> Result<HandshakeReply, Refusal> {
    let fields = split_nul_fields(payload)?;
    if fields.len() < 2 {
        return Err(Refusal::BadFraming {
            part: "tws_handshake",
            detail: format!("expected >= 2 NUL-delimited fields, got {}", fields.len()),
        });
    }
    let server_version = fields[0]
        .parse::<u32>()
        .map_err(|_| Refusal::BadFieldType {
            field: "serverVersion",
            expected: "unsigned integer",
        })?;
    Ok(HandshakeReply {
        server_version,
        connection_time: SourceInstant::OriginText(fields[1].to_owned()),
    })
}

fn split_nul_fields(payload: &[u8]) -> Result<Vec<&str>, Refusal> {
    let text = std::str::from_utf8(payload).map_err(|_| Refusal::InvalidUtf8)?;
    let trimmed = match text.strip_suffix('\0') {
        Some(t) => t,
        None => text,
    };
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    Ok(trimmed.split('\0').collect())
}

/// Parse source instant from IBKR `TickString` (`tickType` 45/88 = Unix sec; 48/77 = RTVolume ms).
fn tick_string_instant(tick_type: i32, value: &str) -> Option<SourceInstant> {
    match tick_type {
        45 | 88 => match value.trim().parse::<i64>() {
            Ok(secs) => Some(SourceInstant::UnixSeconds(secs)),
            Err(_) => None,
        },
        48 | 77 => {
            let mut parts = value.split(';');
            let _price = parts.next()?;
            let _size = parts.next()?;
            let ts_str = parts.next()?;
            match ts_str.trim().parse::<i64>() {
                Ok(ms) => Some(SourceInstant::UnixMillis(ms)),
                Err(_) => None,
            }
        }
        _ => None,
    }
}

/// Closed enumeration of IBKR TWS inbound message projections.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InboundKind {
    ManagedAccounts {
        accounts: Vec<String>,
    },
    NextValidId {
        order_id: i32,
    },
    ErrorMessage {
        id: Option<i32>,
        error_code: Option<i32>,
        error_msg: Option<String>,
    },
    TickPrice {
        req_id: i32,
        tick_type: i32,
    },
    TickSize {
        req_id: i32,
        tick_type: i32,
    },
    TickString {
        req_id: i32,
        tick_type: i32,
    },
    TickGeneric {
        req_id: i32,
        tick_type: i32,
    },
    TickSnapshotEnd {
        req_id: i32,
    },
    MarketDataType {
        req_id: i32,
        market_data_type: MarketDataType,
    },
    MarketDepth {
        req_id: i32,
        is_l2: bool,
    },
    ContractData {
        req_id: i32,
        con_id: Option<i32>,
        symbol: Option<String>,
    },
    ContractDataEnd {
        req_id: i32,
    },
    SecDefOptParameter {
        req_id: i32,
        underlying_con_id: Option<i32>,
    },
    SecDefOptParameterEnd {
        req_id: i32,
    },
    CurrentTime,
    CurrentTimeInMillis,
    Position {
        account: Option<String>,
        con_id: Option<i32>,
    },
    PositionEnd,
    AccountSummary {
        req_id: i32,
        account: Option<String>,
    },
    AccountSummaryEnd {
        req_id: i32,
    },
    AccountValue {
        account: Option<String>,
    },
    PortfolioValue {
        account: Option<String>,
    },
    AccountUpdateTime,
    AccountDataEnd {
        account: Option<String>,
    },
    ExecutionDetails {
        req_id: i32,
        exec_id: Option<String>,
    },
    ExecutionDetailsEnd {
        req_id: i32,
    },
    OpenOrder {
        order_id: Option<i32>,
    },
    OrderStatus {
        order_id: Option<i32>,
    },
    ConfigResponse {
        req_id: i32,
        read_only_api: Option<bool>,
        auto_logoff_time: Option<String>,
        auto_logoff_type: Option<String>,
    },
    /// Other documented IBKR canonical message ID from TWS 10.53's closed table.
    OtherDocumented {
        canonical_id: u32,
    },
}

/// Decoded wire projection of one IBKR TWS inbound payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    pub canonical_id: u32,
    pub kind: InboundKind,
    pub req_id: Option<i32>,
    pub is_end_marker: bool,
    pub source_instant: Option<SourceInstant>,
    pub subject_keys: Vec<SubjectKey>,
}

fn is_documented_canonical_id(id: u32) -> bool {
    matches!(
        id,
        1..=21
            | 45..=46
            | 49..=50
            | 52..=55
            | 57..=59
            | 61..=68
            | 71..=111
    )
}

fn extract_contract_keys(raw: &[u8]) -> Result<(Option<i32>, Option<String>), Refusal> {
    let mut r = PbReader::new(raw);
    let mut con_id = None;
    let mut symbol = None;
    while let Some((f, v)) = r.next_field()? {
        match f {
            1 => con_id = Some(pb_as_i32(v, "Contract.conId")?),
            2 => symbol = Some(pb_as_str(v, "Contract.symbol")?.to_owned()),
            _ => {}
        }
    }
    Ok((con_id, symbol))
}

/// Strictly decode one `v226..228` TWS protobuf payload (`[u32_be wire_msg_id][protobuf]`).
pub fn decode_v228(payload: &[u8]) -> Result<Projection, Refusal> {
    if payload.len() < 4 {
        return Err(Refusal::Truncated {
            part: "tws_v228_wire_msg_id",
            needed: 4,
            actual: payload.len(),
        });
    }
    let id_bytes: [u8; 4] = [payload[0], payload[1], payload[2], payload[3]];
    let wire_id = u32::from_be_bytes(id_bytes);
    if wire_id <= PROTOBUF_MSG_ID_OFFSET {
        return Err(Refusal::BadFraming {
            part: "tws_v228_wire_msg_id",
            detail: format!(
                "expected wire_msg_id > {PROTOBUF_MSG_ID_OFFSET} for protobuf frame, got {wire_id}"
            ),
        });
    }
    let canonical_id = wire_id - PROTOBUF_MSG_ID_OFFSET;
    let body = &payload[4..];
    let mut r = PbReader::new(body);
    let mut subject_keys = Vec::new();
    let mut source_instant = None;
    let mut req_id = None;
    let mut is_end_marker = false;

    let kind = match canonical_id {
        15 => {
            let mut accounts = Vec::new();
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    let s = pb_as_str(v, "ManagedAccounts.accountsList")?;
                    for acct in s.split(',') {
                        let t = acct.trim();
                        if !t.is_empty() {
                            accounts.push(t.to_owned());
                            subject_keys.push(SubjectKey::new("ibkr.account", t));
                        }
                    }
                }
            }
            InboundKind::ManagedAccounts { accounts }
        }
        9 => {
            let mut order_id = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    order_id = Some(pb_as_i32(v, "NextValidId.orderId")?);
                }
            }
            let oid = order_id.ok_or(Refusal::MissingField {
                field: "NextValidId.orderId",
            })?;
            InboundKind::NextValidId { order_id: oid }
        }
        4 => {
            let mut id = None;
            let mut error_code = None;
            let mut error_msg = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => {
                        let v_id = pb_as_i32(v, "ErrorMessage.id")?;
                        id = Some(v_id);
                        if v_id >= 0 {
                            req_id = Some(v_id);
                        }
                    }
                    2 => {
                        let ms = pb_as_i64(v, "ErrorMessage.errorTime")?;
                        source_instant = Some(SourceInstant::UnixMillis(ms));
                    }
                    3 => error_code = Some(pb_as_i32(v, "ErrorMessage.errorCode")?),
                    4 => error_msg = Some(pb_as_str(v, "ErrorMessage.errorMsg")?.to_owned()),
                    _ => {}
                }
            }
            InboundKind::ErrorMessage {
                id,
                error_code,
                error_msg,
            }
        }
        1 => {
            let mut rid = None;
            let mut tick_type = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "TickPrice.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickPrice.tickType")?),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "TickPrice.reqId",
            })?;
            let tt = tick_type.ok_or(Refusal::MissingField {
                field: "TickPrice.tickType",
            })?;
            req_id = Some(r_id);
            InboundKind::TickPrice {
                req_id: r_id,
                tick_type: tt,
            }
        }
        2 => {
            let mut rid = None;
            let mut tick_type = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "TickSize.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickSize.tickType")?),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "TickSize.reqId",
            })?;
            let tt = tick_type.ok_or(Refusal::MissingField {
                field: "TickSize.tickType",
            })?;
            req_id = Some(r_id);
            InboundKind::TickSize {
                req_id: r_id,
                tick_type: tt,
            }
        }
        45 => {
            let mut rid = None;
            let mut tick_type = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "TickGeneric.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickGeneric.tickType")?),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "TickGeneric.reqId",
            })?;
            let tt = tick_type.ok_or(Refusal::MissingField {
                field: "TickGeneric.tickType",
            })?;
            req_id = Some(r_id);
            InboundKind::TickGeneric {
                req_id: r_id,
                tick_type: tt,
            }
        }
        46 => {
            let mut rid = None;
            let mut tick_type = None;
            let mut value_str = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "TickString.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickString.tickType")?),
                    3 => value_str = Some(pb_as_str(v, "TickString.value")?.to_owned()),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "TickString.reqId",
            })?;
            let tt = tick_type.ok_or(Refusal::MissingField {
                field: "TickString.tickType",
            })?;
            req_id = Some(r_id);
            if let Some(ref val) = value_str {
                source_instant = tick_string_instant(tt, val);
            }
            InboundKind::TickString {
                req_id: r_id,
                tick_type: tt,
            }
        }
        57 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "TickSnapshotEnd.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "TickSnapshotEnd.reqId",
            })?;
            req_id = Some(r_id);
            is_end_marker = true;
            InboundKind::TickSnapshotEnd { req_id: r_id }
        }
        58 => {
            let mut rid = None;
            let mut mdt_raw = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "MarketDataType.reqId")?),
                    2 => mdt_raw = Some(pb_as_i32(v, "MarketDataType.marketDataType")?),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "MarketDataType.reqId",
            })?;
            let mdt = MarketDataType::from_i32(mdt_raw.ok_or(Refusal::MissingField {
                field: "MarketDataType.marketDataType",
            })?)?;
            req_id = Some(r_id);
            InboundKind::MarketDataType {
                req_id: r_id,
                market_data_type: mdt,
            }
        }
        12 | 13 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "MarketDepth.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "MarketDepth.reqId",
            })?;
            req_id = Some(r_id);
            InboundKind::MarketDepth {
                req_id: r_id,
                is_l2: canonical_id == 13,
            }
        }
        10 | 18 => {
            let mut rid = None;
            let mut con_id = None;
            let mut symbol = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "ContractData.reqId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let (c, s) = extract_contract_keys(raw)?;
                            con_id = c;
                            symbol = s;
                        }
                    }
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "ContractData.reqId",
            })?;
            req_id = Some(r_id);
            if let Some(cid) = con_id {
                subject_keys.push(SubjectKey::new("ibkr.con_id", cid.to_string()));
            }
            InboundKind::ContractData {
                req_id: r_id,
                con_id,
                symbol,
            }
        }
        52 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "ContractDataEnd.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "ContractDataEnd.reqId",
            })?;
            req_id = Some(r_id);
            is_end_marker = true;
            InboundKind::ContractDataEnd { req_id: r_id }
        }
        75 => {
            let mut rid = None;
            let mut underlying_con_id = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "SecDefOptParameter.reqId")?),
                    3 => {
                        underlying_con_id =
                            Some(pb_as_i32(v, "SecDefOptParameter.underlyingConId")?)
                    }
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "SecDefOptParameter.reqId",
            })?;
            req_id = Some(r_id);
            if let Some(cid) = underlying_con_id {
                subject_keys.push(SubjectKey::new("ibkr.con_id", cid.to_string()));
            }
            InboundKind::SecDefOptParameter {
                req_id: r_id,
                underlying_con_id,
            }
        }
        76 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "SecDefOptParameterEnd.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "SecDefOptParameterEnd.reqId",
            })?;
            req_id = Some(r_id);
            is_end_marker = true;
            InboundKind::SecDefOptParameterEnd { req_id: r_id }
        }
        49 => {
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    source_instant = Some(SourceInstant::UnixSeconds(pb_as_i64(
                        v,
                        "CurrentTime.currentTime",
                    )?));
                }
            }
            InboundKind::CurrentTime
        }
        109 => {
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    source_instant = Some(SourceInstant::UnixMillis(pb_as_i64(
                        v,
                        "CurrentTimeInMillis.currentTimeInMillis",
                    )?));
                }
            }
            InboundKind::CurrentTimeInMillis
        }
        61 => {
            let mut account = None;
            let mut con_id = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => account = Some(pb_as_str(v, "Position.account")?.to_owned()),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            con_id = extract_contract_keys(raw)?.0;
                        }
                    }
                    _ => {}
                }
            }
            if let Some(ref a) = account {
                subject_keys.push(SubjectKey::new("ibkr.account", a.clone()));
            }
            if let Some(cid) = con_id {
                subject_keys.push(SubjectKey::new("ibkr.con_id", cid.to_string()));
            }
            InboundKind::Position { account, con_id }
        }
        62 => {
            is_end_marker = true;
            InboundKind::PositionEnd
        }
        63 => {
            let mut rid = None;
            let mut account = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "AccountSummary.reqId")?),
                    2 => account = Some(pb_as_str(v, "AccountSummary.account")?.to_owned()),
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "AccountSummary.reqId",
            })?;
            req_id = Some(r_id);
            if let Some(ref a) = account {
                subject_keys.push(SubjectKey::new("ibkr.account", a.clone()));
            }
            InboundKind::AccountSummary {
                req_id: r_id,
                account,
            }
        }
        64 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "AccountSummaryEnd.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "AccountSummaryEnd.reqId",
            })?;
            req_id = Some(r_id);
            is_end_marker = true;
            InboundKind::AccountSummaryEnd { req_id: r_id }
        }
        6 => {
            let mut account = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 4 {
                    account = Some(pb_as_str(v, "AccountValue.accountName")?.to_owned());
                }
            }
            InboundKind::AccountValue { account }
        }
        7 => {
            let mut account = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 8 {
                    account = Some(pb_as_str(v, "PortfolioValue.accountName")?.to_owned());
                }
            }
            InboundKind::PortfolioValue { account }
        }
        8 => {
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    source_instant = Some(SourceInstant::OriginText(
                        pb_as_str(v, "AccountUpdateTime.timeStamp")?.to_owned(),
                    ));
                }
            }
            InboundKind::AccountUpdateTime
        }
        54 => {
            let mut account = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    account = Some(pb_as_str(v, "AccountDataEnd.accountName")?.to_owned());
                }
            }
            is_end_marker = true;
            InboundKind::AccountDataEnd { account }
        }
        11 => {
            let mut rid = None;
            let mut exec_id = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "ExecutionDetails.reqId")?),
                    3 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut er = PbReader::new(raw);
                            while let Some((ef, ev)) = er.next_field()? {
                                match ef {
                                    2 => {
                                        exec_id =
                                            Some(pb_as_str(ev, "Execution.execId")?.to_owned())
                                    }
                                    3 => {
                                        source_instant = Some(SourceInstant::OriginText(
                                            pb_as_str(ev, "Execution.time")?.to_owned(),
                                        ));
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "ExecutionDetails.reqId",
            })?;
            req_id = Some(r_id);
            InboundKind::ExecutionDetails {
                req_id: r_id,
                exec_id,
            }
        }
        55 => {
            let mut rid = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    rid = Some(pb_as_i32(v, "ExecutionDetailsEnd.reqId")?);
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "ExecutionDetailsEnd.reqId",
            })?;
            req_id = Some(r_id);
            is_end_marker = true;
            InboundKind::ExecutionDetailsEnd { req_id: r_id }
        }
        5 => {
            let mut order_id = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    order_id = Some(pb_as_i32(v, "OpenOrder.orderId")?);
                }
            }
            InboundKind::OpenOrder { order_id }
        }
        3 => {
            let mut order_id = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    order_id = Some(pb_as_i32(v, "OrderStatus.orderId")?);
                }
            }
            InboundKind::OrderStatus { order_id }
        }
        110 => {
            let mut rid = None;
            let mut read_only_api = None;
            let mut auto_logoff_time = None;
            let mut auto_logoff_type = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => rid = Some(pb_as_i32(v, "ConfigResponse.reqId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut lr = PbReader::new(raw);
                            while let Some((lf, lv)) = lr.next_field()? {
                                match lf {
                                    1 => {
                                        auto_logoff_time = Some(
                                            pb_as_str(lv, "LockAndExitConfig.autoLogoffTime")?
                                                .to_owned(),
                                        );
                                    }
                                    3 => {
                                        auto_logoff_type = Some(
                                            pb_as_str(lv, "LockAndExitConfig.autoLogoffType")?
                                                .to_owned(),
                                        );
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    4 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut ar = PbReader::new(raw);
                            while let Some((af, av)) = ar.next_field()? {
                                if af == 2 {
                                    if let PbValue::Bytes(sraw) = av {
                                        let mut sr = PbReader::new(sraw);
                                        while let Some((sf, sv)) = sr.next_field()? {
                                            if sf == 1 {
                                                read_only_api = Some(pb_as_bool(
                                                    sv,
                                                    "ApiSettingsConfig.readOnlyApi",
                                                )?);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let r_id = rid.ok_or(Refusal::MissingField {
                field: "ConfigResponse.reqId",
            })?;
            req_id = Some(r_id);
            InboundKind::ConfigResponse {
                req_id: r_id,
                read_only_api,
                auto_logoff_time,
                auto_logoff_type,
            }
        }
        other if is_documented_canonical_id(other) => {
            // Drain fields strictly to validate protobuf wire framing even for unhandled IDs.
            while r.next_field()?.is_some() {}
            InboundKind::OtherDocumented {
                canonical_id: other,
            }
        }
        unknown => {
            return Err(Refusal::UnknownVariant {
                field: "tws.canonicalMsgId",
                value: unknown.to_string(),
            });
        }
    };

    Ok(Projection {
        canonical_id,
        kind,
        req_id,
        is_end_marker,
        source_instant,
        subject_keys,
    })
}

/// Strictly decode one `v100..187` legacy NUL-delimited ASCII TWS inbound frame.
pub fn decode_v187_text(payload: &[u8]) -> Result<Projection, Refusal> {
    let fields = split_nul_fields(payload)?;
    let first = fields.first().ok_or(Refusal::Truncated {
        part: "tws_v187_msg_id",
        needed: 1,
        actual: 0,
    })?;
    let canonical_id = first.parse::<u32>().map_err(|_| Refusal::BadFieldType {
        field: "tws_v187.msgId",
        expected: "unsigned integer",
    })?;

    let mut subject_keys = Vec::new();
    let mut req_id = None;
    let mut is_end_marker = false;
    let mut source_instant = None;

    let kind = match canonical_id {
        15 => {
            let accts_raw = fields.get(2).ok_or(Refusal::MissingField {
                field: "ManagedAccounts.accountsList",
            })?;
            let mut accounts = Vec::new();
            for a in accts_raw.split(',') {
                let t = a.trim();
                if !t.is_empty() {
                    accounts.push(t.to_owned());
                    subject_keys.push(SubjectKey::new("ibkr.account", t));
                }
            }
            InboundKind::ManagedAccounts { accounts }
        }
        9 => {
            let id_str = fields.get(2).ok_or(Refusal::MissingField {
                field: "NextValidId.orderId",
            })?;
            let order_id = id_str.parse::<i32>().map_err(|_| Refusal::BadFieldType {
                field: "NextValidId.orderId",
                expected: "int32",
            })?;
            InboundKind::NextValidId { order_id }
        }
        4 => {
            let id_str = fields.get(2).ok_or(Refusal::MissingField {
                field: "ErrorMessage.id",
            })?;
            let code_str = fields.get(3).ok_or(Refusal::MissingField {
                field: "ErrorMessage.errorCode",
            })?;
            let msg_str = fields.get(4).ok_or(Refusal::MissingField {
                field: "ErrorMessage.errorMsg",
            })?;
            let id = id_str.parse::<i32>().map_err(|_| Refusal::BadFieldType {
                field: "ErrorMessage.id",
                expected: "int32",
            })?;
            let error_code = code_str.parse::<i32>().map_err(|_| Refusal::BadFieldType {
                field: "ErrorMessage.errorCode",
                expected: "int32",
            })?;
            if id >= 0 {
                req_id = Some(id);
            }
            InboundKind::ErrorMessage {
                id: Some(id),
                error_code: Some(error_code),
                error_msg: Some((*msg_str).to_owned()),
            }
        }
        49 => {
            if let Some(ts_str) = fields.get(2) {
                if let Ok(sec) = ts_str.parse::<i64>() {
                    source_instant = Some(SourceInstant::UnixSeconds(sec));
                }
            }
            InboundKind::CurrentTime
        }
        52 | 54 | 55 | 57 | 62 | 64 | 76 => {
            is_end_marker = true;
            if let Some(s) = fields.get(2) {
                if let Ok(r) = s.parse::<i32>() {
                    req_id = Some(r);
                }
            }
            InboundKind::OtherDocumented { canonical_id }
        }
        other if is_documented_canonical_id(other) => InboundKind::OtherDocumented {
            canonical_id: other,
        },
        unknown => {
            return Err(Refusal::UnknownVariant {
                field: "tws_v187.msgId",
                value: unknown.to_string(),
            });
        }
    };

    Ok(Projection {
        canonical_id,
        kind,
        req_id,
        is_end_marker,
        source_instant,
        subject_keys,
    })
}
