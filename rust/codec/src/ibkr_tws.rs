//! Interactive Brokers TWS API session grammar (`ibkr/tws-api`, `serverVersion` 100..187 text
//! and 226..228 native protobuf).
//!
//! Unified Interactive Brokers TWS API session grammar (`ibkr/tws-api`, `serverVersion` 100..187
//! text and 226..228 native protobuf).
//!
//! One unified [`Request`] enum covers every TWS operation (reads, subscriptions, `ReqOpenOrders`,
//! `PlaceOrder` with `what_if = true` margin preview vs `what_if = false` order submission, and
//! `CancelOrder`), carrying its closed [`NormalizedOperationKind`]. Log-writing requests require
//! the LCF move-consumed `AuthorizedUnit` / `(Handoff, Synced)` boundary in `wire::tws`.
//!
//! Inbound decoder and [`project_node`] (constructing [`exact::tree::Node`] directly) handle:
//! - Handshake reply (`<server_version>\0<connection_time>\0`);
//! - Native protobuf frames (`v226..228`: `[u32_be wire_msg_id][protobuf]`, `wire_msg_id > 200`);
//! - Legacy NUL-delimited ASCII frames (`v100..187`).

use crate::tree::{
    member, node_flag, node_num, node_number_bytes, node_text, slice_ibkr_datetime_node,
    validate_exact_decimal, Member, Node,
};
use crate::{NormalizedOperationKind, Refusal, SourceInstant, SubjectKey};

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

/// Typed IBKR contract descriptor (zero `f64` at API boundary: strike & multiplier are exact
/// decimal strings validated before TWS protobuf encoding).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ContractSpec {
    pub con_id: Option<i32>,
    pub symbol: Option<String>,
    pub sec_type: Option<String>,
    pub last_trade_date_or_contract_month: Option<String>,
    pub strike: Option<String>,
    pub right: Option<String>,
    pub multiplier: Option<String>,
    pub exchange: Option<String>,
    pub primary_exch: Option<String>,
    pub currency: Option<String>,
    pub local_symbol: Option<String>,
    pub trading_class: Option<String>,
    pub include_expired: bool,
}

/// Order side on IBKR TWS (`BUY` or `SELL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderAction {
    Buy,
    Sell,
}

impl OrderAction {
    fn as_str(self) -> &'static str {
        match self {
            OrderAction::Buy => "BUY",
            OrderAction::Sell => "SELL",
        }
    }
}

/// Unified typed outbound TWS API request forms (reads, subscriptions, whatIf margin previews,
/// and order create/cancel — ONE enum per origin carrying closed [`NormalizedOperationKind`]).
#[derive(Debug, Clone, PartialEq, Eq)]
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
        last_n_days: Option<i32>,
    },
    /// Read Gateway configuration (`readOnlyApi`, `lockAndExit.autoLogoffTime`, etc., `v226+`).
    ReqConfig {
        req_id: i32,
    },
    /// Read-back of currently working open orders (`canonicalMsgId = 5`).
    ReqOpenOrders,
    ReqAllOpenOrders,
    ReqCompletedOrders {
        api_only: bool,
    },
    /// Place an order or run a non-mutating `whatIf = true` margin/fee preview (`canonicalMsgId = 3`).
    PlaceOrder {
        order_id: i32,
        contract: ContractSpec,
        action: OrderAction,
        order_type: String,
        total_quantity_decimal: String,
        limit_price_decimal: Option<String>,
        tif: String,
        account: Option<String>,
        what_if: bool,
    },
    /// Cancel a working order by `order_id` (`canonicalMsgId = 4`).
    CancelOrder {
        order_id: i32,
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

fn parse_wire_double(raw: &str, field: &'static str) -> Result<f64, Refusal> {
    validate_exact_decimal(raw, field)?;
    let parsed = raw.parse::<f64>().map_err(|_| Refusal::BadFieldType {
        field,
        expected: "finite decimal number",
    })?;
    if !parsed.is_finite() {
        return Err(Refusal::BadFieldType {
            field,
            expected: "finite decimal number",
        });
    }
    Ok(parsed)
}

fn encode_contract_proto(c: &ContractSpec) -> Result<Vec<u8>, Refusal> {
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
    if let Some(ref strike_s) = c.strike {
        pb_put_double(&mut buf, 5, parse_wire_double(strike_s, "contract.strike")?);
    }
    if let Some(ref s) = c.right {
        pb_put_str(&mut buf, 6, s);
    }
    if let Some(ref mult_s) = c.multiplier {
        pb_put_double(
            &mut buf,
            7,
            parse_wire_double(mult_s, "contract.multiplier")?,
        );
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
    Ok(buf)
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
    /// Closed normalized operation kind derived directly from the request constructor.
    pub fn operation_kind(&self) -> NormalizedOperationKind {
        match self {
            Request::StartApi { .. }
            | Request::ReqMarketDataType { .. }
            | Request::ReqMktData { .. }
            | Request::CancelMktData { .. }
            | Request::ReqMktDepth { .. }
            | Request::CancelMktDepth { .. }
            | Request::ReqContractData { .. }
            | Request::CancelContractData { .. }
            | Request::ReqSecDefOptParams { .. }
            | Request::ReqCurrentTime
            | Request::ReqCurrentTimeInMillis
            | Request::ReqPositions
            | Request::CancelPositions
            | Request::ReqAccountSummary { .. }
            | Request::CancelAccountSummary { .. }
            | Request::ReqAccountData { .. }
            | Request::ReqExecutions { .. }
            | Request::ReqConfig { .. }
            | Request::ReqOpenOrders
            | Request::ReqAllOpenOrders
            | Request::ReqCompletedOrders { .. } => NormalizedOperationKind::Read,
            Request::PlaceOrder { what_if: true, .. } => NormalizedOperationKind::PreviewMargin,
            Request::PlaceOrder { what_if: false, .. } => NormalizedOperationKind::CreateOrder,
            Request::CancelOrder { .. } => NormalizedOperationKind::CancelOrder,
        }
    }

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
                let cbytes = encode_contract_proto(contract)?;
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
                let cbytes = encode_contract_proto(contract)?;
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
                let cbytes = encode_contract_proto(contract)?;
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
                last_n_days,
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
                if let Some(days) = last_n_days {
                    if !(1..=7).contains(days) {
                        return Err(Refusal::RequestBound {
                            parameter: "lastNDays",
                            detail: "IBKR accepts at most seven previous days".to_owned(),
                        });
                    }
                    pb_put_int32(&mut filt, 8, *days);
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
            Request::ReqOpenOrders => 5,
            Request::ReqAllOpenOrders => 16,
            Request::ReqCompletedOrders { api_only } => {
                pb_put_bool(&mut body, 1, *api_only);
                99
            }
            Request::PlaceOrder {
                order_id,
                contract,
                action,
                order_type,
                total_quantity_decimal,
                limit_price_decimal,
                tif,
                account,
                what_if,
            } => {
                validate_contract_target(contract)?;
                if order_type.is_empty() || tif.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "order_type/tif",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(total_quantity_decimal, "total_quantity_decimal")?;
                let mut ord = Vec::new();
                pb_put_int32(&mut ord, 2, *order_id);
                pb_put_str(&mut ord, 5, action.as_str());
                pb_put_str(&mut ord, 6, total_quantity_decimal);
                pb_put_str(&mut ord, 8, order_type);
                if let Some(ref lmt) = limit_price_decimal {
                    pb_put_double(&mut ord, 9, parse_wire_double(lmt, "limit_price_decimal")?);
                }
                pb_put_str(&mut ord, 11, tif);
                if let Some(ref acct) = account {
                    if !acct.is_empty() {
                        pb_put_str(&mut ord, 12, acct);
                    }
                }
                if *what_if {
                    pb_put_bool(&mut ord, 128, true);
                }
                let cbytes = encode_contract_proto(contract)?;
                pb_put_int32(&mut body, 1, *order_id);
                pb_put_bytes(&mut body, 2, &cbytes);
                pb_put_bytes(&mut body, 3, &ord);
                3
            }
            Request::CancelOrder { order_id } => {
                pb_put_int32(&mut body, 1, *order_id);
                4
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
    Fixed64(f64),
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
                let raw = self.take(8)?;
                let arr: [u8; 8] = raw.try_into().map_err(|_| Refusal::Truncated {
                    part: "protobuf_fixed64",
                    needed: 8,
                    actual: raw.len(),
                })?;
                PbValue::Fixed64(f64::from_le_bytes(arr))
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
        PbValue::Fixed64(_) | PbValue::Bytes(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "varint int32",
        }),
    }
}

fn pb_as_i64(val: PbValue<'_>, field: &'static str) -> Result<i64, Refusal> {
    match val {
        PbValue::Varint(v) => Ok(pb_u64_to_i64(v)),
        PbValue::Fixed64(_) | PbValue::Bytes(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "varint int64",
        }),
    }
}

fn pb_as_bool(val: PbValue<'_>, field: &'static str) -> Result<bool, Refusal> {
    match val {
        PbValue::Varint(0) => Ok(false),
        PbValue::Varint(1) => Ok(true),
        PbValue::Varint(_) | PbValue::Fixed64(_) | PbValue::Bytes(_) | PbValue::Fixed32 => {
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
        PbValue::Varint(_) | PbValue::Fixed64(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "utf8 string",
        }),
    }
}

/// The fields of a TWS text unit. Each field is terminated by NUL, so what follows the last
/// terminator is empty; a unit whose last field has no terminator is not of the grammar.
fn split_nul_fields(payload: &[u8]) -> Result<Vec<&str>, Refusal> {
    let text = std::str::from_utf8(payload).map_err(|_| Refusal::InvalidUtf8)?;
    let mut fields: Vec<&str> = text.split('\0').collect();
    match fields.pop() {
        Some("") => Ok(fields),
        Some(_) | None => Err(Refusal::BadFraming {
            part: "tws_text_fields",
            detail: "the last field has no NUL terminator".to_owned(),
        }),
    }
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
    OpenOrdersEnd,
    CompletedOrdersEnd,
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
        53 => {
            is_end_marker = true;
            InboundKind::OpenOrdersEnd
        }
        102 => {
            is_end_marker = true;
            InboundKind::CompletedOrdersEnd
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

fn push_num(members: &mut Vec<Member>, key: &[u8], val: impl ToString) {
    members.push(member(key, node_num(val)));
}

fn push_text(members: &mut Vec<Member>, key: &[u8], val: &str) {
    members.push(member(key, node_text(val.as_bytes())));
}

fn push_fixed64(members: &mut Vec<Member>, key: &[u8], val: f64) -> Result<(), Refusal> {
    if !val.is_finite() {
        return Err(Refusal::BadFraming {
            part: "tws_fixed64",
            detail: "non-finite IEEE-754 float".to_owned(),
        });
    }
    if val == 0.0 {
        members.push(member(key, node_number_bytes(b"0")));
        return Ok(());
    }
    let s = val.to_string();
    members.push(member(key, node_number_bytes(s.as_bytes())));
    Ok(())
}

fn pb_as_f64(val: PbValue<'_>, field: &'static str) -> Result<f64, Refusal> {
    match val {
        PbValue::Fixed64(v) => Ok(v),
        PbValue::Varint(_) | PbValue::Bytes(_) | PbValue::Fixed32 => Err(Refusal::BadFieldType {
            field,
            expected: "fixed64 double",
        }),
    }
}

/// The tree of the server's reply to the client's opening: the first unit a session receives,
/// which is the reply by its place in the session and by nothing in its bytes. It is two
/// NUL-terminated fields, the server version and the connection time in the gateway's date-time
/// grammar, and its tree is `{handshake: true, serverVersion, connectionTime}`, the time as
/// written.
pub fn project_handshake_node(payload: &[u8]) -> Result<Node, Refusal> {
    let fields = split_nul_fields(payload)?;
    let [version, time] = fields.as_slice() else {
        return Err(Refusal::BadFraming {
            part: "tws_handshake",
            detail: format!("{} NUL-terminated fields, not 2", fields.len()),
        });
    };
    if version.is_empty() || !version.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Refusal::BadFieldType {
            field: "serverVersion",
            expected: "decimal digits",
        });
    }
    let server_version = version.parse::<u32>().map_err(|_| Refusal::BadFieldType {
        field: "serverVersion",
        expected: "an unsigned 32-bit integer",
    })?;
    crate::tree::slice_ibkr_datetime_node(time)?;
    Ok(Node::Object {
        members: vec![
            member(b"handshake", node_flag(true)),
            member(b"serverVersion", node_num(server_version)),
            member(b"connectionTime", node_text(time.as_bytes())),
        ],
    })
}

/// Slice a comma-separated IBKR `accountsList` string (grammar-level list encoding) into
/// a `Node::Array` of non-empty account ID `Node::Text` tokens.
fn push_accounts_array(members: &mut Vec<Member>, raw: &str) {
    let items: Vec<Node> = raw
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| node_text(s.as_bytes()))
        .collect();
    members.push(member(b"accounts", Node::Array { items }));
}

fn project_v187_text_node(payload: &[u8]) -> Result<Node, Refusal> {
    let fields = split_nul_fields(payload)?;
    let Some(&first) = fields.first() else {
        return Err(Refusal::BadFraming {
            part: "tws_v187_msg_id",
            detail: "empty TWS v187 frame".to_owned(),
        });
    };
    let msg_id = first.parse::<u32>().map_err(|_| Refusal::BadFraming {
        part: "tws_v187_msg_id",
        detail: format!("invalid integer msg_id `{first}`"),
    })?;
    if !is_documented_canonical_id(msg_id) {
        return Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            value: msg_id.to_string(),
        });
    }
    let mut members = vec![
        member(b"handshake", node_flag(false)),
        member(b"isProtobuf", node_flag(false)),
        member(b"msgId", node_num(msg_id)),
        member(
            b"fields",
            Node::Array {
                items: fields.iter().map(|f| node_text(f.as_bytes())).collect(),
            },
        ),
    ];
    match msg_id {
        15 => {
            if let Some(accts) = fields.get(2) {
                push_accounts_array(&mut members, accts);
            }
        }
        9 => {
            if let Some(oid_str) = fields.get(2) {
                let oid = oid_str.parse::<i32>().map_err(|_| Refusal::BadFieldType {
                    field: "tws.orderId",
                    expected: "i32",
                })?;
                push_num(&mut members, b"orderId", oid);
            }
        }
        4 if fields.len() >= 5 => {
            let id = fields[2]
                .parse::<i32>()
                .map_err(|_| Refusal::BadFieldType {
                    field: "tws.id",
                    expected: "i32",
                })?;
            push_num(&mut members, b"id", id);
            let code = fields[3]
                .parse::<i32>()
                .map_err(|_| Refusal::BadFieldType {
                    field: "tws.errorCode",
                    expected: "i32",
                })?;
            push_num(&mut members, b"errorCode", code);
            push_text(&mut members, b"errorMsg", fields[4]);
        }
        _ => {}
    }
    Ok(Node::Object { members })
}

struct ExecutionDetailsFields<'a> {
    req_id: Option<i32>,
    con_id: Option<i32>,
    symbol: Option<&'a str>,
    sec_type: Option<&'a str>,
    last_trade_date: Option<&'a str>,
    strike: Option<f64>,
    right: Option<&'a str>,
    multiplier: Option<&'a str>,
    contract_exchange: Option<&'a str>,
    currency: Option<&'a str>,
    local_symbol: Option<&'a str>,
    trading_class: Option<&'a str>,
    order_id: Option<i32>,
    exec_id: Option<&'a str>,
    time: Option<&'a str>,
    account: Option<&'a str>,
    exec_exchange: Option<&'a str>,
    side: Option<&'a str>,
    shares: Option<&'a str>,
    price: Option<f64>,
    perm_id: Option<i64>,
    client_id: Option<i32>,
    liquidation: Option<i32>,
    cum_qty: Option<&'a str>,
    avg_price: Option<f64>,
    order_ref: Option<&'a str>,
    last_liquidity: Option<i32>,
    pending_price_revision: Option<bool>,
}

enum TwsProtoFields<'a> {
    ManagedAccounts {
        accounts_list: Option<&'a str>,
    },
    NextValidId {
        order_id: Option<i32>,
    },
    ErrorMessage {
        id: Option<i32>,
        error_time: Option<i64>,
        error_code: Option<i32>,
        error_msg: Option<&'a str>,
    },
    OrderStatus {
        order_id: Option<i32>,
        status: Option<&'a str>,
        filled: Option<&'a str>,
        remaining: Option<&'a str>,
        avg_fill_price: Option<f64>,
        perm_id: Option<i64>,
    },
    OpenOrder {
        order_id: Option<i32>,
        con_id: Option<i32>,
        perm_id: Option<i64>,
        completed_status: Option<&'a str>,
        order_account: Option<&'a str>,
        what_if_status: Option<&'a str>,
        init_margin_change: Option<f64>,
        maint_margin_change: Option<f64>,
        equity_with_loan_change: Option<f64>,
        commission_and_fees: Option<f64>,
    },
    AccountValue {
        key: Option<&'a str>,
        value: Option<&'a str>,
        currency: Option<&'a str>,
        account: Option<&'a str>,
    },
    ExecutionDetails(Box<ExecutionDetailsFields<'a>>),
    MarketDepth {
        req_id: Option<i32>,
        position: Option<i32>,
        operation: Option<i32>,
        side: Option<i32>,
        price: Option<f64>,
        size: Option<&'a str>,
    },
    TickPrice {
        req_id: Option<i32>,
        tick_type: Option<i32>,
        price: Option<f64>,
    },
    TickSize {
        req_id: Option<i32>,
        tick_type: Option<i32>,
        size: Option<&'a str>,
    },
    TickString {
        req_id: Option<i32>,
        tick_type: Option<i32>,
        value: Option<&'a str>,
    },
    MarketDataType {
        req_id: Option<i32>,
        market_data_type: Option<i32>,
    },
    Commission {
        exec_id: Option<&'a str>,
        commission_and_fees: Option<f64>,
        currency: Option<&'a str>,
        realized_pnl: Option<f64>,
        bond_yield: Option<f64>,
        yield_redemption_date: Option<i32>,
    },
    Position {
        account: Option<&'a str>,
        con_id: Option<i32>,
        symbol: Option<&'a str>,
        position: Option<&'a str>,
        avg_cost: Option<f64>,
    },
    AccountSummary {
        req_id: Option<i32>,
        account: Option<&'a str>,
        tag: Option<&'a str>,
        value: Option<&'a str>,
        currency: Option<&'a str>,
    },
    ContractData {
        req_id: Option<i32>,
        con_id: Option<i32>,
        symbol: Option<&'a str>,
    },
    SecDefOptParameter {
        req_id: Option<i32>,
        underlying_con_id: Option<i32>,
    },
    CurrentTime {
        current_time: Option<i64>,
    },
    CurrentTimeInMillis {
        current_time_in_millis: Option<i64>,
    },
    EndWithReqId {
        req_id: Option<i32>,
    },
    EndWithAccount {
        account_name: Option<&'a str>,
    },
    Other,
}

fn parse_v228_proto_fields<'a>(
    canonical_id: u32,
    body: &'a [u8],
) -> Result<TwsProtoFields<'a>, Refusal> {
    let mut r = PbReader::new(body);
    match canonical_id {
        15 => {
            let mut accounts_list = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    accounts_list = Some(pb_as_str(v, "ManagedAccounts.accountsList")?);
                }
            }
            Ok(TwsProtoFields::ManagedAccounts { accounts_list })
        }
        9 => {
            let mut order_id = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    order_id = Some(pb_as_i32(v, "NextValidId.orderId")?);
                }
            }
            Ok(TwsProtoFields::NextValidId { order_id })
        }
        4 => {
            let mut id = None;
            let mut error_time = None;
            let mut error_code = None;
            let mut error_msg = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => id = Some(pb_as_i32(v, "ErrorMessage.id")?),
                    2 => error_time = Some(pb_as_i64(v, "ErrorMessage.errorTime")?),
                    3 => error_code = Some(pb_as_i32(v, "ErrorMessage.errorCode")?),
                    4 => error_msg = Some(pb_as_str(v, "ErrorMessage.errorMsg")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::ErrorMessage {
                id,
                error_time,
                error_code,
                error_msg,
            })
        }
        3 => {
            let mut order_id = None;
            let mut status = None;
            let mut filled = None;
            let mut remaining = None;
            let mut avg_fill_price = None;
            let mut perm_id = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => order_id = Some(pb_as_i32(v, "OrderStatus.orderId")?),
                    2 => status = Some(pb_as_str(v, "OrderStatus.status")?),
                    3 => filled = Some(pb_as_str(v, "OrderStatus.filled")?),
                    4 => remaining = Some(pb_as_str(v, "OrderStatus.remaining")?),
                    5 => avg_fill_price = Some(pb_as_f64(v, "OrderStatus.avgFillPrice")?),
                    6 => perm_id = Some(pb_as_i64(v, "OrderStatus.permId")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::OrderStatus {
                order_id,
                status,
                filled,
                remaining,
                avg_fill_price,
                perm_id,
            })
        }
        5 | 101 => {
            let mut order_id = None;
            let mut order_account = None;
            let mut con_id = None;
            let mut perm_id = None;
            let mut completed_status = None;
            let mut what_if_status = None;
            let mut init_margin_change = None;
            let mut maint_margin_change = None;
            let mut equity_with_loan_change = None;
            let mut commission_and_fees = None;
            while let Some((f, v)) = r.next_field()? {
                let field = if canonical_id == 101 { f + 1 } else { f };
                match field {
                    1 => order_id = Some(pb_as_i32(v, "OpenOrder.orderId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            con_id = extract_contract_keys(raw)?.0;
                        }
                    }
                    3 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut or = PbReader::new(raw);
                            while let Some((of, ov)) = or.next_field()? {
                                match of {
                                    3 => perm_id = Some(pb_as_i64(ov, "Order.permId")?),
                                    12 => order_account = Some(pb_as_str(ov, "Order.account")?),
                                    _ => {}
                                }
                            }
                        }
                    }
                    4 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut sr = PbReader::new(raw);
                            while let Some((sf, sv)) = sr.next_field()? {
                                match sf {
                                    1 => what_if_status = Some(pb_as_str(sv, "OrderState.status")?),
                                    5 => {
                                        init_margin_change =
                                            Some(pb_as_f64(sv, "OrderState.initMarginChange")?)
                                    }
                                    6 => {
                                        maint_margin_change =
                                            Some(pb_as_f64(sv, "OrderState.maintMarginChange")?)
                                    }
                                    7 => {
                                        equity_with_loan_change =
                                            Some(pb_as_f64(sv, "OrderState.equityWithLoanChange")?)
                                    }
                                    11 => {
                                        commission_and_fees =
                                            Some(pb_as_f64(sv, "OrderState.commissionAndFees")?)
                                    }
                                    30 => {
                                        completed_status =
                                            Some(pb_as_str(sv, "OrderState.completedStatus")?)
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::OpenOrder {
                order_id,
                order_account,
                con_id,
                perm_id,
                completed_status,
                what_if_status,
                init_margin_change,
                maint_margin_change,
                equity_with_loan_change,
                commission_and_fees,
            })
        }
        6 => {
            let mut key = None;
            let mut value = None;
            let mut currency = None;
            let mut account = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => key = Some(pb_as_str(v, "AccountValue.key")?),
                    2 => value = Some(pb_as_str(v, "AccountValue.value")?),
                    3 => currency = Some(pb_as_str(v, "AccountValue.currency")?),
                    4 => account = Some(pb_as_str(v, "AccountValue.accountName")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::AccountValue {
                key,
                value,
                currency,
                account,
            })
        }
        11 => {
            let mut req_id = None;
            let mut con_id = None;
            let mut symbol = None;
            let mut sec_type = None;
            let mut last_trade_date = None;
            let mut strike = None;
            let mut right = None;
            let mut multiplier = None;
            let mut contract_exchange = None;
            let mut currency = None;
            let mut local_symbol = None;
            let mut trading_class = None;
            let mut order_id = None;
            let mut exec_id = None;
            let mut time = None;
            let mut account = None;
            let mut exec_exchange = None;
            let mut side = None;
            let mut shares = None;
            let mut price = None;
            let mut perm_id = None;
            let mut client_id = None;
            let mut liquidation = None;
            let mut cum_qty = None;
            let mut avg_price = None;
            let mut order_ref = None;
            let mut last_liquidity = None;
            let mut pending_price_revision = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "ExecutionDetails.reqId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut cr = PbReader::new(raw);
                            while let Some((cf, cv)) = cr.next_field()? {
                                match cf {
                                    1 => con_id = Some(pb_as_i32(cv, "Contract.conId")?),
                                    2 => symbol = Some(pb_as_str(cv, "Contract.symbol")?),
                                    3 => sec_type = Some(pb_as_str(cv, "Contract.secType")?),
                                    4 => {
                                        last_trade_date = Some(pb_as_str(
                                            cv,
                                            "Contract.lastTradeDateOrContractMonth",
                                        )?)
                                    }
                                    5 => strike = Some(pb_as_f64(cv, "Contract.strike")?),
                                    6 => right = Some(pb_as_str(cv, "Contract.right")?),
                                    7 => multiplier = Some(pb_as_str(cv, "Contract.multiplier")?),
                                    8 => {
                                        contract_exchange =
                                            Some(pb_as_str(cv, "Contract.exchange")?)
                                    }
                                    9 => currency = Some(pb_as_str(cv, "Contract.currency")?),
                                    10 => {
                                        local_symbol = Some(pb_as_str(cv, "Contract.localSymbol")?)
                                    }
                                    11 => {
                                        trading_class =
                                            Some(pb_as_str(cv, "Contract.tradingClass")?)
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    3 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut er = PbReader::new(raw);
                            while let Some((ef, ev)) = er.next_field()? {
                                match ef {
                                    1 => order_id = Some(pb_as_i32(ev, "Execution.orderId")?),
                                    2 => exec_id = Some(pb_as_str(ev, "Execution.execId")?),
                                    3 => time = Some(pb_as_str(ev, "Execution.time")?),
                                    4 => account = Some(pb_as_str(ev, "Execution.account")?),
                                    5 => exec_exchange = Some(pb_as_str(ev, "Execution.exchange")?),
                                    6 => side = Some(pb_as_str(ev, "Execution.side")?),
                                    7 => shares = Some(pb_as_str(ev, "Execution.shares")?),
                                    8 => price = Some(pb_as_f64(ev, "Execution.price")?),
                                    9 => perm_id = Some(pb_as_i64(ev, "Execution.permId")?),
                                    10 => client_id = Some(pb_as_i32(ev, "Execution.clientId")?),
                                    11 => {
                                        liquidation = Some(pb_as_i32(ev, "Execution.liquidation")?)
                                    }
                                    12 => cum_qty = Some(pb_as_str(ev, "Execution.cumQty")?),
                                    13 => avg_price = Some(pb_as_f64(ev, "Execution.avgPrice")?),
                                    14 => order_ref = Some(pb_as_str(ev, "Execution.orderRef")?),
                                    18 => {
                                        last_liquidity =
                                            Some(pb_as_i32(ev, "Execution.lastLiquidity")?)
                                    }
                                    19 => {
                                        pending_price_revision = Some(
                                            pb_as_i32(ev, "Execution.pendingPriceRevision")? != 0,
                                        )
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::ExecutionDetails(Box::new(
                ExecutionDetailsFields {
                    req_id,
                    con_id,
                    symbol,
                    sec_type,
                    last_trade_date,
                    strike,
                    right,
                    multiplier,
                    contract_exchange,
                    currency,
                    local_symbol,
                    trading_class,
                    order_id,
                    exec_id,
                    time,
                    account,
                    exec_exchange,
                    side,
                    shares,
                    price,
                    perm_id,
                    client_id,
                    liquidation,
                    cum_qty,
                    avg_price,
                    order_ref,
                    last_liquidity,
                    pending_price_revision,
                },
            )))
        }
        12 | 13 => {
            let mut req_id = None;
            let mut position = None;
            let mut operation = None;
            let mut side = None;
            let mut price = None;
            let mut size = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "MarketDepth.reqId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut dr = PbReader::new(raw);
                            while let Some((df, dv)) = dr.next_field()? {
                                match df {
                                    1 => {
                                        position = Some(pb_as_i32(dv, "MarketDepthData.position")?)
                                    }
                                    2 => {
                                        operation =
                                            Some(pb_as_i32(dv, "MarketDepthData.operation")?)
                                    }
                                    3 => side = Some(pb_as_i32(dv, "MarketDepthData.side")?),
                                    4 => price = Some(pb_as_f64(dv, "MarketDepthData.price")?),
                                    5 => size = Some(pb_as_str(dv, "MarketDepthData.size")?),
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::MarketDepth {
                req_id,
                position,
                operation,
                side,
                price,
                size,
            })
        }
        1 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut price = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickPrice.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickPrice.tickType")?),
                    3 => price = Some(pb_as_f64(v, "TickPrice.price")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::TickPrice {
                req_id,
                tick_type,
                price,
            })
        }
        2 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut size = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickSize.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickSize.tickType")?),
                    3 => size = Some(pb_as_str(v, "TickSize.size")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::TickSize {
                req_id,
                tick_type,
                size,
            })
        }
        46 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut value = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickString.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickString.tickType")?),
                    3 => value = Some(pb_as_str(v, "TickString.value")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::TickString {
                req_id,
                tick_type,
                value,
            })
        }
        58 => {
            let mut req_id = None;
            let mut market_data_type = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "MarketDataType.reqId")?),
                    2 => market_data_type = Some(pb_as_i32(v, "MarketDataType.marketDataType")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::MarketDataType {
                req_id,
                market_data_type,
            })
        }
        59 => {
            let mut exec_id = None;
            let mut commission_and_fees = None;
            let mut currency = None;
            let mut realized_pnl = None;
            let mut bond_yield = None;
            let mut yield_redemption_date = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => exec_id = Some(pb_as_str(v, "CommissionAndFeesReport.execId")?),
                    2 => {
                        commission_and_fees =
                            Some(pb_as_f64(v, "CommissionAndFeesReport.commissionAndFees")?)
                    }
                    3 => currency = Some(pb_as_str(v, "CommissionAndFeesReport.currency")?),
                    4 => realized_pnl = Some(pb_as_f64(v, "CommissionAndFeesReport.realizedPNL")?),
                    5 => bond_yield = Some(pb_as_f64(v, "CommissionAndFeesReport.bondYield")?),
                    6 => {
                        yield_redemption_date =
                            Some(pb_as_i32(v, "CommissionAndFeesReport.yieldRedemptionDate")?)
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::Commission {
                exec_id,
                commission_and_fees,
                currency,
                realized_pnl,
                bond_yield,
                yield_redemption_date,
            })
        }

        61 => {
            let mut account = None;
            let mut con_id = None;
            let mut symbol = None;
            let mut position = None;
            let mut avg_cost = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => account = Some(pb_as_str(v, "Position.account")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut cr = PbReader::new(raw);
                            while let Some((cf, cv)) = cr.next_field()? {
                                match cf {
                                    1 => con_id = Some(pb_as_i32(cv, "Contract.conId")?),
                                    2 => symbol = Some(pb_as_str(cv, "Contract.symbol")?),
                                    _ => {}
                                }
                            }
                        }
                    }
                    3 => position = Some(pb_as_str(v, "Position.position")?),
                    4 => avg_cost = Some(pb_as_f64(v, "Position.avgCost")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::Position {
                account,
                con_id,
                symbol,
                position,
                avg_cost,
            })
        }
        63 => {
            let mut req_id = None;
            let mut account = None;
            let mut tag = None;
            let mut value = None;
            let mut currency = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "AccountSummary.reqId")?),
                    2 => account = Some(pb_as_str(v, "AccountSummary.account")?),
                    3 => tag = Some(pb_as_str(v, "AccountSummary.tag")?),
                    4 => value = Some(pb_as_str(v, "AccountSummary.value")?),
                    5 => currency = Some(pb_as_str(v, "AccountSummary.currency")?),
                    _ => {}
                }
            }
            Ok(TwsProtoFields::AccountSummary {
                req_id,
                account,
                tag,
                value,
                currency,
            })
        }
        10 | 18 => {
            let mut req_id = None;
            let mut con_id = None;
            let mut symbol = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "ContractData.reqId")?),
                    2 => {
                        if let PbValue::Bytes(raw) = v {
                            let mut cr = PbReader::new(raw);
                            while let Some((cf, cv)) = cr.next_field()? {
                                match cf {
                                    1 => con_id = Some(pb_as_i32(cv, "Contract.conId")?),
                                    2 => symbol = Some(pb_as_str(cv, "Contract.symbol")?),
                                    _ => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::ContractData {
                req_id,
                con_id,
                symbol,
            })
        }
        75 => {
            let mut req_id = None;
            let mut underlying_con_id = None;
            while let Some((f, v)) = r.next_field()? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "SecDefOptParameter.reqId")?),
                    3 => {
                        underlying_con_id =
                            Some(pb_as_i32(v, "SecDefOptParameter.underlyingConId")?)
                    }
                    _ => {}
                }
            }
            Ok(TwsProtoFields::SecDefOptParameter {
                req_id,
                underlying_con_id,
            })
        }
        49 => {
            let mut current_time = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    current_time = Some(pb_as_i64(v, "CurrentTime.currentTime")?);
                }
            }
            Ok(TwsProtoFields::CurrentTime { current_time })
        }
        109 => {
            let mut current_time_in_millis = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    current_time_in_millis =
                        Some(pb_as_i64(v, "CurrentTimeInMillis.currentTimeInMillis")?);
                }
            }
            Ok(TwsProtoFields::CurrentTimeInMillis {
                current_time_in_millis,
            })
        }
        52 | 55 | 57 | 64 | 76 => {
            let mut req_id = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "EndMarker.reqId")?);
                }
            }
            Ok(TwsProtoFields::EndWithReqId { req_id })
        }
        54 => {
            let mut account_name = None;
            while let Some((f, v)) = r.next_field()? {
                if f == 1 {
                    account_name = Some(pb_as_str(v, "AccountDataEnd.accountName")?);
                }
            }
            Ok(TwsProtoFields::EndWithAccount { account_name })
        }
        other if is_documented_canonical_id(other) => {
            while r.next_field()?.is_some() {}
            Ok(TwsProtoFields::Other)
        }
        unknown => Err(Refusal::UnknownVariant {
            field: "tws.canonicalMsgId",
            value: unknown.to_string(),
        }),
    }
}

/// Project one raw IBKR TWS frame (handshake, `v100..187` NUL-delimited text, or `v226..228`
/// native protobuf) directly into a whole [`exact::tree::Node`], or return [`Refusal`] when the
/// frame is not of the TWS grammar.
/// Grammar of what the desk sends on a TWS session: its requests, each a protobuf frame
/// `[u32_be wire_msg_id][protobuf]` whose `wire_msg_id` is the request's canonical id plus
/// [`PROTOBUF_MSG_ID_OFFSET`], read into the tree its row describes: the request's kind
/// (`canonicalMsgId`) and its own fields. The frame's wire id and its being protobuf are how the
/// transport writes that kind, so they are no members of the act. The exact inverse of
/// [`Request::to_v228_payload`], so an act is written and read back as itself.
pub const SENT_GRAMMAR: &str = "ibkr/tws-api/sent";

/// A member of an act's tree, by its key.
fn act_member<'a>(act: &'a Node, key: &'static str) -> Result<&'a Node, Refusal> {
    let Node::Object { members } = act else {
        return Err(Refusal::BadFieldType {
            field: "tws_request",
            expected: "object",
        });
    };
    members
        .iter()
        .find(|m| m.key.bytes() == key.as_bytes())
        .map(|m| &m.value)
        .ok_or(Refusal::MissingField { field: key })
}

fn act_i32(act: &Node, key: &'static str) -> Result<i32, Refusal> {
    match act_member(act, key)? {
        Node::Number { bytes } => match std::str::from_utf8(bytes.bytes()).map(str::parse::<i32>) {
            Ok(Ok(value)) => Ok(value),
            Ok(Err(_)) | Err(_) => Err(Refusal::BadFieldType {
                field: key,
                expected: "int32",
            }),
        },
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Text { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFieldType {
            field: key,
            expected: "number",
        }),
    }
}

/// An act's list of texts, joined by IBKR's separator for such a list: the comma.
fn act_list_text(act: &Node, key: &'static str) -> Result<String, Refusal> {
    let Node::Array { items } = act_member(act, key)? else {
        return Err(Refusal::BadFieldType {
            field: key,
            expected: "list",
        });
    };
    let mut texts = Vec::with_capacity(items.len());
    for item in items {
        let Node::Text { bytes } = item else {
            return Err(Refusal::BadFieldType {
                field: key,
                expected: "text",
            });
        };
        // A tag holds no separator, so the joined list reads back as the same tags.
        if bytes.bytes().contains(&b',') {
            return Err(Refusal::BadFieldType {
                field: key,
                expected: "a tag without a comma",
            });
        }
        texts.push(std::str::from_utf8(bytes.bytes()).map_err(|_| Refusal::InvalidUtf8)?);
    }
    Ok(texts.join(","))
}

fn act_text(act: &Node, key: &'static str) -> Result<String, Refusal> {
    match act_member(act, key)? {
        Node::Text { bytes } => {
            String::from_utf8(bytes.bytes().to_vec()).map_err(|_| Refusal::InvalidUtf8)
        }
        Node::Object { .. }
        | Node::Array { .. }
        | Node::Number { .. }
        | Node::Flag { .. }
        | Node::Null => Err(Refusal::BadFieldType {
            field: key,
            expected: "text",
        }),
    }
}

/// The request an act in [`SENT_GRAMMAR`] is, by its canonical message id: the requests whose
/// rows the catalog describes.
pub fn request_of(act: &Node) -> Result<Request, Refusal> {
    match act_i32(act, "canonicalMsgId")? {
        62 => Ok(Request::ReqAccountSummary {
            req_id: act_i32(act, "reqId")?,
            group: act_text(act, "group")?,
            tags: act_list_text(act, "tags")?,
        }),
        63 => Ok(Request::CancelAccountSummary {
            req_id: act_i32(act, "reqId")?,
        }),
        7 => Ok(Request::ReqExecutions {
            req_id: act_i32(act, "reqId")?,
            acct_code: None,
            symbol: None,
            sec_type: None,
            exchange: None,
            last_n_days: match act_member(act, "lastNDays") {
                Ok(_) => Some(act_i32(act, "lastNDays")?),
                Err(Refusal::MissingField { .. }) => None,
                Err(error) => return Err(error),
            },
        }),
        16 => Ok(Request::ReqAllOpenOrders),
        99 => match act_member(act, "apiOnly")? {
            Node::Flag { value } => Ok(Request::ReqCompletedOrders { api_only: *value }),
            _ => Err(Refusal::BadFieldType {
                field: "apiOnly",
                expected: "boolean",
            }),
        },
        61 => Ok(Request::ReqPositions),
        64 => Ok(Request::CancelPositions),
        other => Err(Refusal::UnknownVariant {
            field: "canonicalMsgId",
            value: other.to_string(),
        }),
    }
}

/// The tree of a request the desk sent on a TWS session ([`SENT_GRAMMAR`]): its frame's ids,
/// and each field its message states, by the field numbers [`Request::to_v228_payload`] writes.
/// A field a request's message does not state, or a message of no request described, is refused.
pub fn project_request_node(payload: &[u8]) -> Result<Node, Refusal> {
    let Some((id, body)) = payload.split_first_chunk::<4>() else {
        return Err(Refusal::Truncated {
            part: "tws_v228_wire_msg_id",
            needed: 4,
            actual: payload.len(),
        });
    };
    let wire_id = u32::from_be_bytes(*id);
    if wire_id <= PROTOBUF_MSG_ID_OFFSET {
        return Err(Refusal::BadFraming {
            part: "tws_v228_wire_msg_id",
            detail: format!(
                "a request's wire_msg_id is above {PROTOBUF_MSG_ID_OFFSET}, not {wire_id}"
            ),
        });
    }
    let canonical_id = wire_id - PROTOBUF_MSG_ID_OFFSET;
    let mut members = vec![member(b"canonicalMsgId", node_num(canonical_id))];
    let mut reader = PbReader::new(body);
    while let Some((field, value)) = reader.next_field()? {
        match (canonical_id, field) {
            (7 | 62 | 63, 1) => push_num(&mut members, b"reqId", pb_as_i32(value, "reqId")?),
            (62, 2) => push_text(&mut members, b"group", pb_as_str(value, "group")?),
            // IBKR states the tags as "a comma separated list with the desired tags": the tree holds
            // that list, each tag a text, and the act's tags are joined back with the comma.
            (62, 3) => {
                let items = pb_as_str(value, "tags")?
                    .split(',')
                    .map(|tag| node_text(tag.as_bytes()))
                    .collect();
                members.push(member(b"tags", Node::Array { items }));
            }
            (7, 2) => {
                let PbValue::Bytes(raw) = value else {
                    return Err(Refusal::BadFieldType {
                        field: "executionFilter",
                        expected: "protobuf message",
                    });
                };
                let mut filter = PbReader::new(raw);
                while let Some((field, value)) = filter.next_field()? {
                    if field != 8 {
                        return Err(Refusal::BadFraming {
                            part: "tws_execution_filter",
                            detail: format!(
                                "the execution read does not model filter field {field}"
                            ),
                        });
                    }
                    push_num(&mut members, b"lastNDays", pb_as_i32(value, "lastNDays")?);
                }
            }
            (99, 1) => members.push(member(b"apiOnly", node_flag(pb_as_bool(value, "apiOnly")?))),
            (7 | 16 | 61..=64 | 99, other) => {
                return Err(Refusal::BadFraming {
                    part: "tws_request_field",
                    detail: format!("request {canonical_id} states no field {other}"),
                })
            }
            (other, _) => {
                return Err(Refusal::UnknownVariant {
                    field: "canonicalMsgId",
                    value: other.to_string(),
                })
            }
        }
    }
    if !matches!(canonical_id, 7 | 16 | 61..=64 | 99) {
        return Err(Refusal::UnknownVariant {
            field: "canonicalMsgId",
            value: canonical_id.to_string(),
        });
    }
    Ok(Node::Object { members })
}

pub fn project_node(payload: &[u8]) -> Result<Node, Refusal> {
    if let Some(&first) = payload.first() {
        if first.is_ascii_digit() && payload.contains(&0u8) {
            return project_v187_text_node(payload);
        }
    }

    if payload.len() < 4 {
        return Err(Refusal::Truncated {
            part: "tws_v228_wire_msg_id",
            needed: 4,
            actual: payload.len(),
        });
    }
    let wire_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    if wire_id <= PROTOBUF_MSG_ID_OFFSET {
        return Err(Refusal::BadFraming {
            part: "tws_v228_wire_msg_id",
            detail: format!(
                "expected wire_msg_id > {PROTOBUF_MSG_ID_OFFSET} for protobuf frame, got {wire_id}"
            ),
        });
    }
    let canonical_id = wire_id - PROTOBUF_MSG_ID_OFFSET;
    let parsed = parse_v228_proto_fields(canonical_id, &payload[4..])?;

    let mut members = vec![
        member(b"handshake", node_flag(false)),
        member(b"wireMsgId", node_num(wire_id)),
        member(b"canonicalMsgId", node_num(canonical_id)),
        member(b"isProtobuf", node_flag(true)),
    ];

    match parsed {
        TwsProtoFields::ManagedAccounts { accounts_list } => {
            if let Some(s) = accounts_list {
                push_accounts_array(&mut members, s);
            }
        }
        TwsProtoFields::NextValidId { order_id } => {
            if let Some(v) = order_id {
                push_num(&mut members, b"orderId", v);
            }
        }
        TwsProtoFields::ErrorMessage {
            id,
            error_time,
            error_code,
            error_msg,
        } => {
            if let Some(v) = id {
                push_num(&mut members, b"id", v);
            }
            if let Some(v) = error_time {
                push_num(&mut members, b"errorTime", v);
            }
            if let Some(v) = error_code {
                push_num(&mut members, b"errorCode", v);
            }
            if let Some(s) = error_msg {
                push_text(&mut members, b"errorMsg", s);
            }
        }
        TwsProtoFields::OrderStatus {
            order_id,
            status,
            filled,
            remaining,
            avg_fill_price,
            perm_id,
        } => {
            if let Some(v) = order_id {
                push_num(&mut members, b"orderId", v);
            }
            if let Some(s) = status {
                push_text(&mut members, b"status", s);
            }
            if let Some(s) = filled {
                push_text(&mut members, b"filled", s);
            }
            if let Some(s) = remaining {
                push_text(&mut members, b"remaining", s);
            }
            if let Some(v) = avg_fill_price {
                push_fixed64(&mut members, b"avgFillPrice", v)?;
            }
            if let Some(v) = perm_id {
                push_num(&mut members, b"permId", v);
            }
        }
        TwsProtoFields::OpenOrder {
            order_id,
            order_account,
            con_id,
            perm_id,
            completed_status,
            what_if_status,
            init_margin_change,
            maint_margin_change,
            equity_with_loan_change,
            commission_and_fees,
        } => {
            if let Some(v) = order_id {
                push_num(&mut members, b"orderId", v);
            }
            if let Some(value) = con_id {
                push_num(&mut members, b"conId", value);
            }
            if let Some(value) = perm_id {
                push_num(&mut members, b"permId", value);
            }
            if let Some(value) = completed_status {
                push_text(&mut members, b"completedStatus", value);
            }
            if let Some(acct) = order_account {
                members.push(member(
                    b"order",
                    Node::Object {
                        members: vec![member(b"account", node_text(acct.as_bytes()))],
                    },
                ));
            }
            if what_if_status.is_some()
                || init_margin_change.is_some()
                || maint_margin_change.is_some()
                || equity_with_loan_change.is_some()
                || commission_and_fees.is_some()
            {
                let mut wi = Vec::new();
                if let Some(s) = what_if_status {
                    push_text(&mut wi, b"status", s);
                }
                if let Some(v) = init_margin_change {
                    push_fixed64(&mut wi, b"initMarginChange", v)?;
                }
                if let Some(v) = maint_margin_change {
                    push_fixed64(&mut wi, b"maintMarginChange", v)?;
                }
                if let Some(v) = equity_with_loan_change {
                    push_fixed64(&mut wi, b"equityWithLoanChange", v)?;
                }
                if let Some(v) = commission_and_fees {
                    push_fixed64(&mut wi, b"commissionAndFees", v)?;
                }
                members.push(member(b"whatIfSummary", Node::Object { members: wi }));
            }
        }
        TwsProtoFields::AccountValue {
            key,
            value,
            currency,
            account,
        } => {
            if let Some(s) = key {
                push_text(&mut members, b"key", s);
            }
            if let Some(s) = value {
                push_text(&mut members, b"value", s);
            }
            if let Some(s) = currency {
                push_text(&mut members, b"currency", s);
            }
            if let Some(s) = account {
                push_text(&mut members, b"account", s);
            }
        }
        TwsProtoFields::ExecutionDetails(ed) => {
            let ExecutionDetailsFields {
                req_id,
                con_id,
                symbol,
                sec_type,
                last_trade_date,
                strike,
                right,
                multiplier,
                contract_exchange,
                currency,
                local_symbol,
                trading_class,
                order_id,
                exec_id,
                time,
                account,
                exec_exchange,
                side,
                shares,
                price,
                perm_id,
                client_id,
                liquidation,
                cum_qty,
                avg_price,
                order_ref,
                last_liquidity,
                pending_price_revision,
            } = *ed;
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            let mut cm = Vec::new();
            if let Some(v) = con_id {
                push_num(&mut cm, b"conId", v);
            }
            if let Some(s) = symbol {
                push_text(&mut cm, b"symbol", s);
            }
            if let Some(s) = sec_type {
                push_text(&mut cm, b"secType", s);
            }
            if let Some(s) = last_trade_date {
                push_text(&mut cm, b"lastTradeDateOrContractMonth", s);
            }
            if let Some(v) = strike {
                push_fixed64(&mut cm, b"strike", v)?;
            }
            if let Some(s) = right {
                push_text(&mut cm, b"right", s);
            }
            if let Some(s) = multiplier {
                push_text(&mut cm, b"multiplier", s);
            }
            if let Some(s) = contract_exchange {
                push_text(&mut cm, b"exchange", s);
            }
            if let Some(s) = currency {
                push_text(&mut cm, b"currency", s);
            }
            if let Some(s) = local_symbol {
                push_text(&mut cm, b"localSymbol", s);
            }
            if let Some(s) = trading_class {
                push_text(&mut cm, b"tradingClass", s);
            }
            if !cm.is_empty() {
                members.push(member(b"contract", Node::Object { members: cm }));
            }
            let mut em = Vec::new();
            if let Some(v) = order_id {
                push_num(&mut em, b"orderId", v);
            }
            if let Some(s) = exec_id {
                push_text(&mut em, b"execId", s);
            }
            if let Some(s) = time {
                em.push(member(b"time", slice_ibkr_datetime_node(s)?));
            }
            if let Some(s) = account {
                push_text(&mut em, b"account", s);
            }
            if let Some(s) = exec_exchange {
                push_text(&mut em, b"exchange", s);
            }
            if let Some(s) = side {
                push_text(&mut em, b"side", s);
            }
            if let Some(s) = shares {
                push_text(&mut em, b"shares", s);
            }
            if let Some(v) = price {
                push_fixed64(&mut em, b"price", v)?;
            }
            if let Some(v) = perm_id {
                push_num(&mut em, b"permId", v);
            }
            if let Some(v) = client_id {
                push_num(&mut em, b"clientId", v);
            }
            if let Some(v) = liquidation {
                push_num(&mut em, b"liquidation", v);
            }
            if let Some(s) = cum_qty {
                push_text(&mut em, b"cumQty", s);
            }
            if let Some(v) = avg_price {
                push_fixed64(&mut em, b"avgPrice", v)?;
            }
            if let Some(s) = order_ref {
                push_text(&mut em, b"orderRef", s);
            }
            if let Some(v) = last_liquidity {
                push_num(&mut em, b"lastLiquidity", v);
            }
            if let Some(v) = pending_price_revision {
                em.push(member(b"pendingPriceRevision", node_flag(v)));
            }
            if !em.is_empty() {
                members.push(member(b"execution", Node::Object { members: em }));
            }
        }
        TwsProtoFields::MarketDepth {
            req_id,
            position,
            operation,
            side,
            price,
            size,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if position.is_some()
                || operation.is_some()
                || side.is_some()
                || price.is_some()
                || size.is_some()
            {
                let mut md = Vec::new();
                if let Some(v) = position {
                    push_num(&mut md, b"position", v);
                }
                if let Some(v) = operation {
                    push_num(&mut md, b"operation", v);
                }
                if let Some(v) = side {
                    push_num(&mut md, b"side", v);
                }
                if let Some(v) = price {
                    push_fixed64(&mut md, b"price", v)?;
                }
                if let Some(s) = size {
                    push_text(&mut md, b"size", s);
                }
                members.push(member(b"marketDepthData", Node::Object { members: md }));
            }
        }
        TwsProtoFields::TickPrice {
            req_id,
            tick_type,
            price,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = tick_type {
                push_num(&mut members, b"tickType", v);
            }
            if let Some(v) = price {
                push_fixed64(&mut members, b"price", v)?;
            }
        }
        TwsProtoFields::TickSize {
            req_id,
            tick_type,
            size,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = tick_type {
                push_num(&mut members, b"tickType", v);
            }
            if let Some(s) = size {
                push_text(&mut members, b"size", s);
            }
        }
        TwsProtoFields::TickString {
            req_id,
            tick_type,
            value,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = tick_type {
                push_num(&mut members, b"tickType", v);
            }
            if let Some(s) = value {
                push_text(&mut members, b"value", s);
            }
        }
        TwsProtoFields::MarketDataType {
            req_id,
            market_data_type,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = market_data_type {
                push_num(&mut members, b"marketDataType", v);
            }
        }
        TwsProtoFields::Commission {
            exec_id,
            commission_and_fees,
            currency,
            realized_pnl,
            bond_yield,
            yield_redemption_date,
        } => {
            if let Some(value) = exec_id {
                push_text(&mut members, b"execId", value);
            }
            if let Some(value) = currency {
                push_text(&mut members, b"currency", value);
            }
            if let Some(value) = commission_and_fees.filter(|value| *value != f64::MAX) {
                push_fixed64(&mut members, b"commissionAndFees", value)?;
            }
            if let Some(value) = realized_pnl.filter(|value| *value != f64::MAX) {
                push_fixed64(&mut members, b"realizedPNL", value)?;
            }
            if let Some(value) = bond_yield.filter(|value| *value != f64::MAX) {
                push_fixed64(&mut members, b"bondYield", value)?;
            }
            if let Some(value) = yield_redemption_date {
                push_num(&mut members, b"yieldRedemptionDate", value);
            }
        }
        TwsProtoFields::Position {
            account,
            con_id,
            symbol,
            position,
            avg_cost,
        } => {
            if let Some(s) = account {
                push_text(&mut members, b"account", s);
            }
            if let Some(v) = con_id {
                push_num(&mut members, b"conId", v);
            }
            if let Some(s) = symbol {
                push_text(&mut members, b"symbol", s);
            }
            if let Some(s) = position {
                push_text(&mut members, b"position", s);
            }
            if let Some(v) = avg_cost {
                push_fixed64(&mut members, b"avgCost", v)?;
            }
        }
        TwsProtoFields::AccountSummary {
            req_id,
            account,
            tag,
            value,
            currency,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(s) = account {
                push_text(&mut members, b"account", s);
            }
            if let Some(s) = tag {
                push_text(&mut members, b"tag", s);
            }
            if let Some(s) = value {
                push_text(&mut members, b"value", s);
            }
            if let Some(s) = currency {
                push_text(&mut members, b"currency", s);
            }
        }
        TwsProtoFields::ContractData {
            req_id,
            con_id,
            symbol,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = con_id {
                push_num(&mut members, b"conId", v);
            }
            if let Some(s) = symbol {
                push_text(&mut members, b"symbol", s);
            }
        }
        TwsProtoFields::SecDefOptParameter {
            req_id,
            underlying_con_id,
        } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
            if let Some(v) = underlying_con_id {
                push_num(&mut members, b"underlyingConId", v);
            }
        }
        TwsProtoFields::CurrentTime { current_time } => {
            if let Some(v) = current_time {
                push_num(&mut members, b"currentTime", v);
            }
        }
        TwsProtoFields::CurrentTimeInMillis {
            current_time_in_millis,
        } => {
            if let Some(v) = current_time_in_millis {
                push_num(&mut members, b"currentTimeInMillis", v);
            }
        }
        TwsProtoFields::EndWithReqId { req_id } => {
            if let Some(v) = req_id {
                push_num(&mut members, b"reqId", v);
            }
        }
        TwsProtoFields::EndWithAccount { account_name } => {
            if let Some(s) = account_name {
                push_text(&mut members, b"accountName", s);
            }
        }
        TwsProtoFields::Other => {}
    }

    Ok(Node::Object { members })
}

#[cfg(test)]
mod sent_tests {
    use super::{project_request_node, PROTOBUF_MSG_ID_OFFSET, SENT_GRAMMAR};
    use crate::encode::{unit, Unit};
    use crate::transport::tws::TRANSPORT;
    use crate::tree::{member, node_num, node_text, Member, Node};

    fn act(canonical: u32, fields: Vec<Member>) -> Node {
        let mut members = vec![member(b"canonicalMsgId", node_num(canonical))];
        members.extend(fields);
        Node::Object { members }
    }

    /// The account read's requests are written as IBKR's protobuf frames and read back as
    /// themselves. Controls: a frame stating a field its request does not state is refused, and
    /// so is a request no row describes.
    #[test]
    fn the_account_reads_are_written_and_read_back_as_themselves() {
        for act in [
            act(
                62,
                vec![
                    member(b"reqId", node_num(9001u32)),
                    member(b"group", node_text(b"All")),
                    member(
                        b"tags",
                        Node::Array {
                            items: vec![
                                node_text(b"NetLiquidation"),
                                node_text(b"TotalCashValue"),
                                node_text(b"$LEDGER:ALL"),
                            ],
                        },
                    ),
                ],
            ),
            act(63, vec![member(b"reqId", node_num(9001u32))]),
            act(61, vec![]),
            act(64, vec![]),
        ] {
            let Ok(Unit::Session(payload)) =
                unit(TRANSPORT, &crate::Grammar::named(SENT_GRAMMAR), &act)
            else {
                panic!("a TWS act is written as a session unit");
            };
            match project_request_node(&payload) {
                Ok(read) => assert!(read == act, "the request read back is another act"),
                Err(refusal) => panic!("the request does not read back: {refusal}"),
            }
        }
        let mut stray = (61 + PROTOBUF_MSG_ID_OFFSET).to_be_bytes().to_vec();
        stray.extend_from_slice(&[0x08, 0x01]);
        assert!(project_request_node(&stray).is_err());
        assert!(unit(
            TRANSPORT,
            &crate::Grammar::named(SENT_GRAMMAR),
            &act(99, vec![])
        )
        .is_err());
    }
}
