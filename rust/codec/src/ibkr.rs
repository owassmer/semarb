//! Interactive Brokers TWS API session grammar (`ibkr/tws-api`, `serverVersion` 100..187 NUL
//! text and 226..228 native protobuf), ported cleanly from `6750c65~1:rust/codec/src/ibkr_tws.rs`
//! and aligned byte-for-byte with IBKR's archived TWS v10.53 `.proto` definitions.
//!
//! Covers:
//! - Handshake framing (`encode_handshake` / `decode_handshake`);
//! - Outbound `v226..228` protobuf request encoding (`Request::to_v228_payload`) and exact
//!   round-trip inverse (`decode_sent_v228`) across reads, subscriptions, `whatIf` margin
//!   previews, `PlaceOrder`, and `CancelOrder`;
//! - Inbound `v226..228` protobuf decoding (`decode_v228`) and `v100..187` NUL-delimited text
//!   decoding (`decode_v187_text`) with zero catch-all fallback on undocumented message IDs;
//! - Canonical [`view::Event`] folding (`decode`) emitting orthogonal `BalanceAttested`,
//!   `ListingDeclared`, `OrderState`, `Fill`, `CashPosted`, `PositionAttested`, and `Report`.

use std::collections::BTreeMap;

use exact::decimal::{read as read_decimal, Exponents};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use view::{Event, OrderIntent};

use crate::num::{
    asset, parse_q_str, parse_rfc3339, unix_millis_instant, unix_secs_instant, usd_asset,
};
use crate::DecodeError;

const ORIGIN: &str = "ibkr";
mod reports;

/// Grammar identifier for IBKR TWS API sessions.
pub const GRAMMAR: &str = "ibkr/tws-api";

/// Sentinel offset added to canonical message IDs for protobuf wire frames (`serverVersion >= 201`).
pub const PROTOBUF_MSG_ID_OFFSET: u32 = 200;

/// Documented hard cap on concurrent `reqMktDepth` subscriptions on a default 100-line account.
pub const MAX_CONCURRENT_DEPTH_SUBS: usize = 3;

// Canonical TWS v228 wire message IDs (`canonical_id + 200`).
pub const MSG_TICK_PRICE: u32 = 201;
pub const MSG_TICK_SIZE: u32 = 202;
pub const MSG_ORDER_STATUS: u32 = 203;
pub const MSG_ERROR: u32 = 204;
pub const MSG_OPEN_ORDER: u32 = 205;
pub const MSG_ACCOUNT_VALUE: u32 = 206;
pub const MSG_PORTFOLIO_VALUE: u32 = 207;
pub const MSG_ACCOUNT_UPDATE_TIME: u32 = 208;
pub const MSG_NEXT_VALID_ID: u32 = 209;
pub const MSG_CONTRACT_DATA: u32 = 210;
pub const MSG_EXECUTION_DATA: u32 = 211;
pub const MSG_MARKET_DEPTH: u32 = 212;
pub const MSG_MARKET_DEPTH_L2: u32 = 213;
pub const MSG_MANAGED_ACCOUNTS: u32 = 215;
pub const MSG_BOND_CONTRACT_DATA: u32 = 218;
pub const MSG_TICK_GENERIC: u32 = 245;
pub const MSG_TICK_STRING: u32 = 246;
pub const MSG_CURRENT_TIME: u32 = 249;
pub const MSG_CONTRACT_DATA_END: u32 = 252;
pub const MSG_OPEN_ORDER_END: u32 = 253;
pub const MSG_ACCOUNT_DOWNLOAD_END: u32 = 254;
pub const MSG_EXECUTION_DATA_END: u32 = 255;
pub const MSG_TICK_SNAPSHOT_END: u32 = 257;
pub const MSG_MARKET_DATA_TYPE: u32 = 258;
pub const MSG_COMMISSION_REPORT: u32 = 259;
pub const MSG_POSITION: u32 = 261;
pub const MSG_POSITION_END: u32 = 262;
pub const MSG_ACCOUNT_SUMMARY: u32 = 263;
pub const MSG_ACCOUNT_SUMMARY_END: u32 = 264;
pub const MSG_SEC_DEF_OPT_PARAMETER: u32 = 275;
pub const MSG_SEC_DEF_OPT_PARAMETER_END: u32 = 276;
pub const MSG_COMPLETED_ORDER: u32 = 301;
pub const MSG_COMPLETED_ORDERS_END: u32 = 302;
pub const MSG_CURRENT_TIME_IN_MILLIS: u32 = 309;
pub const MSG_CONFIG_RESPONSE: u32 = 310;

/// Closed normalized operation class for outbound TWS requests.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperationKind {
    Read,
    PreviewMargin,
    CreateOrder,
    CancelOrder,
}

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

    pub fn from_i32(code: i32) -> Result<Self, DecodeError> {
        match code {
            1 => Ok(MarketDataType::Live),
            2 => Ok(MarketDataType::Frozen),
            3 => Ok(MarketDataType::Delayed),
            4 => Ok(MarketDataType::DelayedFrozen),
            other => Err(DecodeError::new(
                ORIGIN,
                "tws",
                format!("unknown TWS MarketDataType {other}"),
            )),
        }
    }
}

/// One leg inside an atomic IBKR `BAG` combination contract (`ComboLeg.proto`, field 20 on `Contract`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ComboLegSpec {
    pub con_id: i32,
    pub ratio: i32,
    pub action: String,
    pub exchange: String,
    pub open_close: i32,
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
    pub combo_legs: Vec<ComboLegSpec>,
}

impl ContractSpec {
    /// Canonical listing identifier: `local_symbol` when present (e.g. `CFBTC_12072616_46500_YES`),
    /// otherwise `symbol` (e.g. `SPY`), otherwise `conId`.
    pub fn listing_code(&self) -> Option<String> {
        if let Some(ref ls) = self.local_symbol {
            if !ls.is_empty() {
                return Some(ls.clone());
            }
        }
        if let Some(ref sym) = self.symbol {
            if !sym.is_empty() {
                return Some(sym.clone());
            }
        }
        self.con_id.map(|id| format!("conid:{id}"))
    }
}

/// Order side on IBKR TWS (`BUY` or `SELL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderAction {
    Buy,
    Sell,
}

impl OrderAction {
    pub fn as_str(self) -> &'static str {
        match self {
            OrderAction::Buy => "BUY",
            OrderAction::Sell => "SELL",
        }
    }

    pub fn from_str_strict(s: &str) -> Result<Self, DecodeError> {
        match s {
            "BUY" | "BOT" => Ok(OrderAction::Buy),
            "SELL" | "SLD" => Ok(OrderAction::Sell),
            other => Err(DecodeError::new(
                ORIGIN,
                "tws",
                format!("unknown IBKR order action {other:?}"),
            )),
        }
    }

    pub fn to_side(self) -> Side {
        match self {
            OrderAction::Buy => Side::Buy,
            OrderAction::Sell => Side::Sell,
        }
    }
}

/// Unified typed outbound TWS API request forms (reads, subscriptions, `whatIf` margin previews,
/// and order create/cancel).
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
    ReqConfig {
        req_id: i32,
    },
    ReqOpenOrders,
    ReqAllOpenOrders,
    ReqCompletedOrders {
        api_only: bool,
    },
    PlaceOrder {
        order_id: i32,
        contract: ContractSpec,
        action: OrderAction,
        order_type: String,
        total_quantity_decimal: String,
        limit_price_decimal: Option<String>,
        tif: String,
        account: Option<String>,
        order_ref: Option<String>,
        what_if: bool,
    },
    CancelOrder {
        order_id: i32,
    },
}

/// Decoded IBKR TWS v228 control/session message info used by the live TWS worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TwsControl {
    NextValidId(u64),
    ManagedAccounts(String),
    AccountSummaryEnd(u64),
    PositionEnd,
    Error { code: u64, message: String },
    DataMessage(u32),
}

/// Decoded TWS handshake server reply (`<server_version>\0<connection_time>\0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeReply {
    pub server_version: u32,
    pub connection_time: String,
}

/// Decoded `Order` sub-message from `OpenOrder` / `CompletedOrder` (`Order.proto`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OrderMsg {
    pub client_id: Option<i32>,
    pub order_id: Option<i32>,
    pub perm_id: Option<i64>,
    pub action: Option<String>,
    pub total_quantity: Option<String>,
    pub order_type: Option<String>,
    pub limit_price: Option<String>,
    pub tif: Option<String>,
    pub account: Option<String>,
    pub order_ref: Option<String>,
    pub what_if: bool,
}

/// Decoded `OrderState` sub-message from `OpenOrder` / `CompletedOrder` (`OrderState.proto`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OrderStateMsg {
    pub status: Option<String>,
    pub init_margin_before: Option<String>,
    pub maint_margin_before: Option<String>,
    pub equity_with_loan_before: Option<String>,
    pub init_margin_change: Option<String>,
    pub maint_margin_change: Option<String>,
    pub equity_with_loan_change: Option<String>,
    pub init_margin_after: Option<String>,
    pub maint_margin_after: Option<String>,
    pub equity_with_loan_after: Option<String>,
    pub commission_and_fees: Option<String>,
    pub commission_currency: Option<String>,
    pub completed_status: Option<String>,
}

/// Decoded `OpenOrder` / `CompletedOrder` composite message (`OpenOrder.proto`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OpenOrderMsg {
    pub order_id: Option<i32>,
    pub contract: ContractSpec,
    pub order: OrderMsg,
    pub order_state: OrderStateMsg,
    pub is_completed: bool,
}

/// Decoded `ExecutionDetails` message (`ExecutionDetails.proto`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExecutionDetailsMsg {
    pub req_id: Option<i32>,
    pub contract: ContractSpec,
    pub order_id: Option<i32>,
    pub exec_id: Option<String>,
    pub time: Option<String>,
    pub account: Option<String>,
    pub exec_exchange: Option<String>,
    pub side: Option<String>,
    pub shares: Option<String>,
    pub price: Option<String>,
    pub perm_id: Option<i64>,
    pub client_id: Option<i32>,
    pub cum_qty: Option<String>,
    pub avg_price: Option<String>,
    pub order_ref: Option<String>,
    pub last_liquidity: Option<i32>,
}

/// ContractDetails facts that accompany the broker's Contract identity.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ContractDetails {
    pub under_con_id: Option<i32>,
    pub price_magnifier: Option<i32>,
    pub time_zone: Option<String>,
    pub trading_hours: Option<String>,
    pub liquid_hours: Option<String>,
    pub under_symbol: Option<String>,
    pub under_sec_type: Option<String>,
    pub settlement_method: Option<String>,
    pub topic: Option<String>,
    pub description: Option<String>,
    pub question: Option<String>,
}

/// Full typed inbound TWS message decoded from either `v226..228` protobuf or `v100..187` text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TwsMessage {
    ManagedAccounts {
        accounts: Vec<String>,
    },
    NextValidId {
        order_id: i32,
    },
    ErrorMessage {
        id: Option<i32>,
        error_time: Option<i64>,
        error_code: Option<i32>,
        error_msg: Option<String>,
    },
    TickPrice {
        req_id: i32,
        tick_type: i32,
        price: Option<String>,
        size: Option<String>,
    },
    TickSize {
        req_id: i32,
        tick_type: i32,
        size: Option<String>,
    },
    TickString {
        req_id: i32,
        tick_type: i32,
        value: Option<String>,
    },
    TickGeneric {
        req_id: i32,
        tick_type: i32,
        value: Option<String>,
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
        position: Option<i32>,
        operation: Option<i32>,
        side: Option<i32>,
        price: Option<String>,
        size: Option<String>,
    },
    OrderStatus {
        order_id: Option<i32>,
        status: Option<String>,
        filled: Option<String>,
        remaining: Option<String>,
        avg_fill_price: Option<String>,
        perm_id: Option<i64>,
    },
    OpenOrder(Box<OpenOrderMsg>),
    AccountValue {
        key: Option<String>,
        value: Option<String>,
        currency: Option<String>,
        account: Option<String>,
    },
    PortfolioValue {
        account: Option<String>,
        contract: ContractSpec,
    },
    AccountUpdateTime {
        timestamp: Option<String>,
    },
    AccountDataEnd {
        account_name: Option<String>,
    },
    ContractData {
        req_id: i32,
        contract: ContractSpec,
        min_tick: Option<String>,
        details: Box<ContractDetails>,
    },
    ContractDataEnd {
        req_id: i32,
    },
    ExecutionDetails(Box<ExecutionDetailsMsg>),
    ExecutionDetailsEnd {
        req_id: i32,
    },
    CommissionReport {
        exec_id: Option<String>,
        commission_and_fees: Option<String>,
        currency: Option<String>,
        realized_pnl: Option<String>,
    },
    Position {
        account: Option<String>,
        contract: ContractSpec,
        position: Option<String>,
        avg_cost: Option<String>,
    },
    PositionEnd,
    OpenOrdersEnd,
    CompletedOrdersEnd,
    AccountSummary {
        req_id: i32,
        account: Option<String>,
        tag: Option<String>,
        value: Option<String>,
        currency: Option<String>,
    },
    AccountSummaryEnd {
        req_id: i32,
    },
    SecDefOptParameter {
        req_id: i32,
        exchange: Option<String>,
        underlying_con_id: Option<i32>,
        trading_class: Option<String>,
        multiplier: Option<String>,
        expirations: Vec<String>,
    },
    SecDefOptParameterEnd {
        req_id: i32,
    },
    CurrentTime {
        current_time: Option<i64>,
    },
    CurrentTimeInMillis {
        current_time_in_millis: Option<i64>,
    },
    ConfigResponse {
        req_id: i32,
        read_only_api: Option<bool>,
    },
    OtherDocumented {
        canonical_id: u32,
    },
}

/// Encode the TWS client opening handshake `b"API\0" + u32_be(len) + version_string`.
pub fn encode_handshake(
    min_version: u32,
    max_version: u32,
    pace_api: bool,
) -> Result<Vec<u8>, DecodeError> {
    if min_version == 0 || min_version > max_version {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("invalid TWS version range {min_version}..{max_version}"),
        ));
    }
    let ver = if pace_api {
        format!("v{min_version}..{max_version} +PACEAPI")
    } else {
        format!("v{min_version}..{max_version}")
    };
    let len = u32::try_from(ver.len())
        .map_err(|_| DecodeError::new(ORIGIN, "tws", "handshake version length overflow"))?;
    let mut out = Vec::with_capacity(8 + ver.len());
    out.extend_from_slice(b"API\0");
    out.extend_from_slice(&len.to_be_bytes());
    out.extend_from_slice(ver.as_bytes());
    Ok(out)
}

/// Decode a TWS server handshake reply `<server_version>\0<connection_time>\0`.
pub fn decode_handshake(payload: &[u8]) -> Result<HandshakeReply, DecodeError> {
    let fields = split_nul_fields(payload)?;
    if fields.len() != 2 {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!(
                "handshake reply expected 2 NUL fields, got {}",
                fields.len()
            ),
        ));
    }
    let server_version = fields[0].parse::<u32>().map_err(|_| {
        DecodeError::new(
            ORIGIN,
            "tws",
            format!("invalid handshake serverVersion {:?}", fields[0]),
        )
    })?;
    Ok(HandshakeReply {
        server_version,
        connection_time: fields[1].to_owned(),
    })
}

fn validate_contract_target(c: &ContractSpec) -> Result<(), DecodeError> {
    let has_id = c.con_id.is_some();
    let has_sym = c.symbol.as_deref().is_some_and(|s| !s.is_empty());
    let has_local = c.local_symbol.as_deref().is_some_and(|s| !s.is_empty());
    if !has_id && !has_sym && !has_local {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            "TWS rejects empty-symbol queries (Error 321); set con_id, symbol, or local_symbol",
        ));
    }
    Ok(())
}

fn validate_decimal_str(raw: &str, field: &str) -> Result<(), DecodeError> {
    if read_decimal(raw.as_bytes(), Exponents::UpTo { greatest: 64 }).is_none() {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("invalid decimal {raw:?} in {field}"),
        ));
    }
    Ok(())
}

fn parse_wire_double(raw: &str, field: &str) -> Result<f64, DecodeError> {
    validate_decimal_str(raw, field)?;
    let parsed = raw.parse::<f64>().map_err(|_| {
        DecodeError::new(
            ORIGIN,
            "tws",
            format!("invalid finite decimal {raw:?} in {field}"),
        )
    })?;
    if !parsed.is_finite() {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("non-finite double in {field}"),
        ));
    }
    Ok(parsed)
}

fn f64_to_exact_decimal_string(v: f64, field: &str) -> Result<String, DecodeError> {
    if !v.is_finite() {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("non-finite wire double in {field}"),
        ));
    }
    if v == 0.0 {
        return Ok("0".to_owned());
    }
    Ok(format!("{v}"))
}

fn encode_contract_proto(c: &ContractSpec) -> Result<Vec<u8>, DecodeError> {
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
    for leg in &c.combo_legs {
        let mut lb = Vec::new();
        pb_put_int32(&mut lb, 1, leg.con_id);
        pb_put_int32(&mut lb, 2, leg.ratio);
        if !leg.action.is_empty() {
            pb_put_str(&mut lb, 3, &leg.action);
        }
        if !leg.exchange.is_empty() {
            pb_put_str(&mut lb, 4, &leg.exchange);
        }
        if leg.open_close != 0 {
            pb_put_int32(&mut lb, 5, leg.open_close);
        }
        pb_put_bytes(&mut buf, 20, &lb);
    }
    Ok(buf)
}

impl Request {
    /// Closed normalized operation kind derived directly from the request constructor.
    pub fn operation_kind(&self) -> OperationKind {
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
            | Request::ReqCompletedOrders { .. } => OperationKind::Read,
            Request::PlaceOrder { what_if: true, .. } => OperationKind::PreviewMargin,
            Request::PlaceOrder { what_if: false, .. } => OperationKind::CreateOrder,
            Request::CancelOrder { .. } => OperationKind::CancelOrder,
        }
    }

    /// Encode as a `v226..228` TWS message payload `[u32_be (canonical_id + 200)][protobuf_bytes]`.
    pub fn to_v228_payload(&self) -> Result<Vec<u8>, DecodeError> {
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
                // Field 5 (`regulatorySnapshot`) intentionally omitted/false (non-chargeable).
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
                    return Err(DecodeError::new(
                        ORIGIN,
                        "tws",
                        format!("num_rows must be > 0, got {num_rows}"),
                    ));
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
                        return Err(DecodeError::new(
                            ORIGIN,
                            "tws",
                            "IBKR ReqExecutions lastNDays must be in 1..=7",
                        ));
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
                order_ref,
                what_if,
            } => {
                validate_contract_target(contract)?;
                if order_type.is_empty() || tif.is_empty() {
                    return Err(DecodeError::new(
                        ORIGIN,
                        "tws",
                        "PlaceOrder order_type and tif must be non-empty",
                    ));
                }
                validate_decimal_str(total_quantity_decimal, "total_quantity_decimal")?;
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
                if let Some(ref oref) = order_ref {
                    if !oref.is_empty() {
                        pb_put_str(&mut ord, 28, oref);
                    }
                }
                if *what_if {
                    pb_put_bool(&mut ord, 65, true);
                }
                // Per official `Order.proto` line 133: `transmit` (field 66) must be explicitly
                // `true` in protobuf framing so TWS processes both `whatIf` checks and live orders.
                pb_put_bool(&mut ord, 66, true);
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

/// Exact inverse decoder of outbound `v226..228` TWS protobuf request frames.
pub fn decode_sent_v228(payload: &[u8]) -> Result<Request, DecodeError> {
    if payload.len() < 4 {
        return Err(DecodeError::new(
            ORIGIN,
            "tws/sent",
            "sent TWS frame shorter than 4 bytes",
        ));
    }
    let wire_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let Some(canonical_id) = wire_id.checked_sub(PROTOBUF_MSG_ID_OFFSET) else {
        return Err(DecodeError::new(
            ORIGIN,
            "tws/sent",
            format!("sent wire_id {wire_id} <= {PROTOBUF_MSG_ID_OFFSET}"),
        ));
    };
    let body = &payload[4..];
    match canonical_id {
        1 => {
            let mut req_id = 0i32;
            let mut contract = ContractSpec::default();
            let mut generic_tick_list = String::new();
            let mut snapshot = false;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "MarketDataRequest.reqId")?,
                    2 => {
                        contract =
                            decode_contract_proto(pb_as_bytes(v, "MarketDataRequest.contract")?)?
                    }
                    3 => {
                        generic_tick_list =
                            pb_as_str(v, "MarketDataRequest.genericTickList")?.to_owned()
                    }
                    4 => snapshot = pb_as_bool(v, "MarketDataRequest.snapshot")?,
                    _ => {}
                }
            }
            Ok(Request::ReqMktData {
                req_id,
                contract,
                generic_tick_list,
                snapshot,
            })
        }
        2 => {
            let mut req_id = 0i32;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = pb_as_i32(v, "CancelMarketData.reqId")?;
                }
            }
            Ok(Request::CancelMktData { req_id })
        }
        9 => {
            let mut req_id = 0i32;
            let mut contract = ContractSpec::default();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "ContractDataRequest.reqId")?,
                    2 => {
                        contract =
                            decode_contract_proto(pb_as_bytes(v, "ContractDataRequest.contract")?)?
                    }
                    _ => {}
                }
            }
            Ok(Request::ReqContractData { req_id, contract })
        }
        10 => {
            let mut req_id = 0i32;
            let mut contract = ContractSpec::default();
            let mut num_rows = 0i32;
            let mut is_smart_depth = false;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "MarketDepthRequest.reqId")?,
                    2 => {
                        contract =
                            decode_contract_proto(pb_as_bytes(v, "MarketDepthRequest.contract")?)?
                    }
                    3 => num_rows = pb_as_i32(v, "MarketDepthRequest.numRows")?,
                    4 => is_smart_depth = pb_as_bool(v, "MarketDepthRequest.isSmartDepth")?,
                    _ => {}
                }
            }
            Ok(Request::ReqMktDepth {
                req_id,
                contract,
                num_rows,
                is_smart_depth,
            })
        }
        11 => {
            let mut req_id = 0i32;
            let mut is_smart_depth = false;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "CancelMarketDepth.reqId")?,
                    2 => is_smart_depth = pb_as_bool(v, "CancelMarketDepth.isSmartDepth")?,
                    _ => {}
                }
            }
            Ok(Request::CancelMktDepth {
                req_id,
                is_smart_depth,
            })
        }
        49 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::ReqCurrentTime)
        }
        78 => {
            let mut req_id = 0i32;
            let mut underlying_symbol = String::new();
            let mut fut_fop_exchange = String::new();
            let mut underlying_sec_type = String::new();
            let mut underlying_con_id = 0i32;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "SecDefOptParamsRequest.reqId")?,
                    2 => {
                        underlying_symbol =
                            pb_as_str(v, "SecDefOptParamsRequest.underlyingSymbol")?.to_owned()
                    }
                    3 => {
                        fut_fop_exchange =
                            pb_as_str(v, "SecDefOptParamsRequest.futFopExchange")?.to_owned()
                    }
                    4 => {
                        underlying_sec_type =
                            pb_as_str(v, "SecDefOptParamsRequest.underlyingSecType")?.to_owned()
                    }
                    5 => {
                        underlying_con_id = pb_as_i32(v, "SecDefOptParamsRequest.underlyingConId")?
                    }
                    _ => {}
                }
            }
            Ok(Request::ReqSecDefOptParams {
                req_id,
                underlying_symbol,
                fut_fop_exchange,
                underlying_sec_type,
                underlying_con_id,
            })
        }
        105 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::ReqCurrentTimeInMillis)
        }
        106 => {
            let mut req_id = 0i32;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = pb_as_i32(v, "CancelContractData.reqId")?;
                }
            }
            Ok(Request::CancelContractData { req_id })
        }
        71 => {
            let mut client_id = 0i32;
            let mut optional_capabilities = String::new();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => client_id = pb_as_i32(v, "StartApi.clientId")?,
                    2 => {
                        optional_capabilities =
                            pb_as_str(v, "StartApi.optionalCapabilities")?.to_owned()
                    }
                    _ => {}
                }
            }
            Ok(Request::StartApi {
                client_id,
                optional_capabilities,
            })
        }
        59 => {
            let mut mdt = 1i32;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    mdt = pb_as_i32(v, "MarketDataTypeRequest.marketDataType")?;
                }
            }
            Ok(Request::ReqMarketDataType {
                market_data_type: MarketDataType::from_i32(mdt)?,
            })
        }
        61 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::ReqPositions)
        }
        64 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::CancelPositions)
        }
        62 => {
            let mut req_id = 0i32;
            let mut group = String::new();
            let mut tags = String::new();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "AccountSummaryRequest.reqId")?,
                    2 => group = pb_as_str(v, "AccountSummaryRequest.group")?.to_owned(),
                    3 => tags = pb_as_str(v, "AccountSummaryRequest.tags")?.to_owned(),
                    _ => {}
                }
            }
            Ok(Request::ReqAccountSummary {
                req_id,
                group,
                tags,
            })
        }
        63 => {
            let mut req_id = 0i32;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = pb_as_i32(v, "CancelAccountSummary.reqId")?;
                }
            }
            Ok(Request::CancelAccountSummary { req_id })
        }
        7 => {
            let mut req_id = 0i32;
            let mut acct_code = None;
            let mut symbol = None;
            let mut sec_type = None;
            let mut exchange = None;
            let mut last_n_days = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = pb_as_i32(v, "ExecutionRequest.reqId")?,
                    2 => {
                        let raw = pb_as_bytes(v, "ExecutionRequest.executionFilter")?;
                        for (ff, fv) in parse_proto_fields(raw)? {
                            match ff {
                                2 => {
                                    acct_code =
                                        Some(pb_as_str(fv, "ExecutionFilter.acctCode")?.to_owned())
                                }
                                4 => {
                                    symbol =
                                        Some(pb_as_str(fv, "ExecutionFilter.symbol")?.to_owned())
                                }
                                5 => {
                                    sec_type =
                                        Some(pb_as_str(fv, "ExecutionFilter.secType")?.to_owned())
                                }
                                6 => {
                                    exchange =
                                        Some(pb_as_str(fv, "ExecutionFilter.exchange")?.to_owned())
                                }
                                8 => {
                                    last_n_days = Some(pb_as_i32(fv, "ExecutionFilter.lastNDays")?)
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(Request::ReqExecutions {
                req_id,
                acct_code,
                symbol,
                sec_type,
                exchange,
                last_n_days,
            })
        }
        5 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::ReqOpenOrders)
        }
        16 => {
            let _ = parse_proto_fields(body)?;
            Ok(Request::ReqAllOpenOrders)
        }
        99 => {
            let mut api_only = false;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    api_only = pb_as_bool(v, "CompletedOrdersRequest.apiOnly")?;
                }
            }
            Ok(Request::ReqCompletedOrders { api_only })
        }
        3 => {
            let mut order_id = 0i32;
            let mut contract = ContractSpec::default();
            let mut order = OrderMsg::default();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => order_id = pb_as_i32(v, "PlaceOrderRequest.orderId")?,
                    2 => {
                        contract =
                            decode_contract_proto(pb_as_bytes(v, "PlaceOrderRequest.contract")?)?
                    }
                    3 => order = decode_order_proto(pb_as_bytes(v, "PlaceOrderRequest.order")?)?,
                    _ => {}
                }
            }
            let action_str = order.action.as_deref().ok_or_else(|| {
                DecodeError::new(ORIGIN, "tws/sent", "PlaceOrder missing Order.action")
            })?;
            let action = OrderAction::from_str_strict(action_str)?;
            let order_type = order.order_type.ok_or_else(|| {
                DecodeError::new(ORIGIN, "tws/sent", "PlaceOrder missing Order.orderType")
            })?;
            let total_quantity_decimal = order.total_quantity.ok_or_else(|| {
                DecodeError::new(ORIGIN, "tws/sent", "PlaceOrder missing Order.totalQuantity")
            })?;
            let tif = order.tif.ok_or_else(|| {
                DecodeError::new(ORIGIN, "tws/sent", "PlaceOrder missing Order.tif")
            })?;
            Ok(Request::PlaceOrder {
                order_id,
                contract,
                action,
                order_type,
                total_quantity_decimal,
                limit_price_decimal: order.limit_price,
                tif,
                account: order.account,
                order_ref: order.order_ref,
                what_if: order.what_if,
            })
        }
        4 => {
            let mut order_id = 0i32;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    order_id = pb_as_i32(v, "CancelOrderRequest.orderId")?;
                }
            }
            Ok(Request::CancelOrder { order_id })
        }
        other => Err(DecodeError::new(
            ORIGIN,
            "tws/sent",
            format!("unhandled sent TWS canonical msg_id {other}"),
        )),
    }
}

/// Build a native `v228` TWS [`Request::PlaceOrder`] directly from a validated custodian order
/// JSON body (`contract`, `action`, `order_type`, `total_quantity`, `limit_price`, `tif`,
/// optional `what_if`), binding `order_ref = client_order_id` on `Order.proto` field 28.
pub fn place_order_from_wire_json(
    order_id: i32,
    account: &str,
    client_order_id: &str,
    body: &serde_json::Value,
) -> Result<Request, &'static str> {
    let obj = body.as_object().ok_or("missing_order_body")?;
    let cobj = obj
        .get("contract")
        .and_then(serde_json::Value::as_object)
        .ok_or("missing_order_contract")?;
    if (!account.is_empty() && obj.get("account").is_some_and(|v|v.as_str()!=Some(account)))
        || (!client_order_id.is_empty() && obj.get("order_ref").is_some_and(|v|v.as_str()!=Some(client_order_id))){
        return Err("broker_identity_mismatch");
    }
    let con_id=match cobj.get("con_id"){
        Some(v)=>Some(i32::try_from(v.as_i64().filter(|id|*id>0).ok_or("invalid_contract_id")?).map_err(|_|"invalid_contract_id")?),
        None=>None,
    };
    let exchange = cobj
        .get("exchange")
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_owned);
    let currency = cobj
        .get("currency")
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.is_empty())
        .map(str::to_owned);
    // When `con_id` is supplied, address the contract minimally by `con_id + exchange + currency`
    // (avoiding IBKR Error 10372 on timestamped `lastTradeDateOrContractMonth` strings).
    let contract = if con_id.is_some() {
        ContractSpec {
            con_id,
            exchange,
            currency,
            ..ContractSpec::default()
        }
    } else {
        ContractSpec {
            con_id: None,
            symbol: cobj
                .get("symbol")
                .and_then(serde_json::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_owned),
            sec_type: cobj
                .get("sec_type")
                .and_then(serde_json::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_owned),
            local_symbol: cobj
                .get("local_symbol")
                .and_then(serde_json::Value::as_str)
                .filter(|s| !s.is_empty())
                .map(str::to_owned),
            exchange,
            currency,
            ..ContractSpec::default()
        }
    };
    let action = match obj.get("action").and_then(serde_json::Value::as_str) {
        Some("BUY") => OrderAction::Buy,
        Some("SELL") => OrderAction::Sell,
        _ => return Err("invalid_order_body_side"),
    };
    let order_type = obj
        .get("order_type")
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or("invalid_order_body_config")?
        .to_owned();
    let total_quantity_decimal = match obj.get("total_quantity") {
        Some(serde_json::Value::String(s)) if !s.is_empty() => s.clone(),
        Some(serde_json::Value::Number(n)) => n.to_string(),
        _ => return Err("invalid_order_body_qty"),
    };
    let limit_price_decimal = match obj.get("limit_price") {
        Some(serde_json::Value::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(serde_json::Value::Number(n)) => Some(n.to_string()),
        None | Some(serde_json::Value::Null) => None,
        _ => return Err("invalid_order_body_price"),
    };
    let tif = obj
        .get("tif")
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.is_empty())
        .ok_or("invalid_order_time_in_force")?
        .to_owned();
    let what_if = matches!(obj.get("what_if"), Some(serde_json::Value::Bool(true)));
    let acct = if !account.is_empty() {
        Some(account.to_owned())
    } else {
        obj.get("account")
            .and_then(serde_json::Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
    };
    let oref = if !client_order_id.is_empty() {
        Some(client_order_id.to_owned())
    } else {
        obj.get("order_ref")
            .and_then(serde_json::Value::as_str)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
    };
    Ok(Request::PlaceOrder {
        order_id,
        contract,
        action,
        order_type,
        total_quantity_decimal,
        limit_price_decimal,
        tif,
        account: acct,
        order_ref: oref,
        what_if,
    })
}

/// Encode a TWS v228 `ReqAccountSummary` (msg_id = 62 + 200 = 262) protobuf frame requesting
/// AvailableFunds, NetLiquidation, and TotalCashValue.
pub fn encode_req_account_summary(req_id: u32) -> Vec<u8> {
    let rid = i32::try_from(req_id).expect("req_id fits i32");
    Request::ReqAccountSummary {
        req_id: rid,
        group: "All".to_owned(),
        tags: "AvailableFunds,NetLiquidation,TotalCashValue".to_owned(),
    }
    .to_v228_payload()
    .expect("valid ReqAccountSummary")
}

/// Encode a TWS v228 `CancelAccountSummary` (msg_id = 63 + 200 = 263) protobuf frame.
pub fn encode_cancel_account_summary(req_id: u32) -> Vec<u8> {
    let rid = i32::try_from(req_id).expect("req_id fits i32");
    Request::CancelAccountSummary { req_id: rid }
        .to_v228_payload()
        .expect("valid CancelAccountSummary")
}

/// Encode a TWS v228 `ReqPositions` (msg_id = 61 + 200 = 261) frame.
pub fn encode_req_positions() -> Vec<u8> {
    Request::ReqPositions
        .to_v228_payload()
        .expect("valid ReqPositions")
}

pub(crate) fn is_documented_canonical_id(id: u32) -> bool {
    matches!(
        id,
        1..=21 | 45..=46 | 49..=50 | 52..=55 | 57..=59 | 61..=68 | 71..=111
    )
}

fn decode_contract_proto(raw: &[u8]) -> Result<ContractSpec, DecodeError> {
    let mut c = ContractSpec::default();
    for (f, v) in parse_proto_fields(raw)? {
        match f {
            1 => c.con_id = Some(pb_as_i32(v, "Contract.conId")?),
            2 => c.symbol = Some(pb_as_str(v, "Contract.symbol")?.to_owned()),
            3 => c.sec_type = Some(pb_as_str(v, "Contract.secType")?.to_owned()),
            4 => {
                c.last_trade_date_or_contract_month =
                    Some(pb_as_str(v, "Contract.lastTradeDateOrContractMonth")?.to_owned())
            }
            5 => {
                let d = pb_as_f64(v, "Contract.strike")?;
                c.strike = Some(f64_to_exact_decimal_string(d, "Contract.strike")?);
            }
            6 => c.right = Some(pb_as_str(v, "Contract.right")?.to_owned()),
            7 => match v {
                ProtoVal::Fixed64(bits) => {
                    let d = f64::from_bits(bits);
                    c.multiplier = Some(f64_to_exact_decimal_string(d, "Contract.multiplier")?);
                }
                ProtoVal::Bytes(b) => {
                    c.multiplier = Some(proto_utf8("tws", b)?);
                }
                ProtoVal::Varint(_) | ProtoVal::Fixed32 => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        "tws",
                        "Contract.multiplier unexpected wire type",
                    ));
                }
            },
            8 => c.exchange = Some(pb_as_str(v, "Contract.exchange")?.to_owned()),
            9 => c.primary_exch = Some(pb_as_str(v, "Contract.primaryExch")?.to_owned()),
            10 => c.currency = Some(pb_as_str(v, "Contract.currency")?.to_owned()),
            11 => c.local_symbol = Some(pb_as_str(v, "Contract.localSymbol")?.to_owned()),
            12 => c.trading_class = Some(pb_as_str(v, "Contract.tradingClass")?.to_owned()),
            18 => c.include_expired = pb_as_bool(v, "Contract.includeExpired")?,
            20 => {
                let raw_leg = pb_as_bytes(v, "Contract.comboLegs")?;
                let mut leg = ComboLegSpec::default();
                for (lf, lv) in parse_proto_fields(raw_leg)? {
                    match lf {
                        1 => leg.con_id = pb_as_i32(lv, "ComboLeg.conId")?,
                        2 => leg.ratio = pb_as_i32(lv, "ComboLeg.ratio")?,
                        3 => leg.action = pb_as_str(lv, "ComboLeg.action")?.to_owned(),
                        4 => leg.exchange = pb_as_str(lv, "ComboLeg.exchange")?.to_owned(),
                        5 => leg.open_close = pb_as_i32(lv, "ComboLeg.openClose")?,
                        _ => {}
                    }
                }
                c.combo_legs.push(leg);
            }
            _ => {}
        }
    }
    Ok(c)
}

fn decode_order_proto(raw: &[u8]) -> Result<OrderMsg, DecodeError> {
    let mut o = OrderMsg::default();
    for (f, v) in parse_proto_fields(raw)? {
        match f {
            1 => o.client_id = Some(pb_as_i32(v, "Order.clientId")?),
            2 => o.order_id = Some(pb_as_i32(v, "Order.orderId")?),
            3 => o.perm_id = Some(pb_as_i64(v, "Order.permId")?),
            5 => o.action = Some(pb_as_str(v, "Order.action")?.to_owned()),
            6 => o.total_quantity = Some(pb_as_str(v, "Order.totalQuantity")?.to_owned()),
            8 => o.order_type = Some(pb_as_str(v, "Order.orderType")?.to_owned()),
            9 => {
                let d = pb_as_f64(v, "Order.lmtPrice")?;
                o.limit_price = Some(f64_to_exact_decimal_string(d, "Order.lmtPrice")?);
            }
            11 => o.tif = Some(pb_as_str(v, "Order.tif")?.to_owned()),
            12 => o.account = Some(pb_as_str(v, "Order.account")?.to_owned()),
            28 => o.order_ref = Some(pb_as_str(v, "Order.orderRef")?.to_owned()),
            65 => o.what_if = pb_as_bool(v, "Order.whatIf")?,
            _ => {}
        }
    }
    Ok(o)
}

fn decode_order_state_proto(raw: &[u8]) -> Result<OrderStateMsg, DecodeError> {
    let mut s = OrderStateMsg::default();
    for (f, v) in parse_proto_fields(raw)? {
        match f {
            1 => s.status = Some(pb_as_str(v, "OrderState.status")?.to_owned()),
            2 => {
                s.init_margin_before = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.initMarginBefore")?,
                    "OrderState.initMarginBefore",
                )?)
            }
            3 => {
                s.maint_margin_before = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.maintMarginBefore")?,
                    "OrderState.maintMarginBefore",
                )?)
            }
            4 => {
                s.equity_with_loan_before = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.equityWithLoanBefore")?,
                    "OrderState.equityWithLoanBefore",
                )?)
            }
            5 => {
                s.init_margin_change = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.initMarginChange")?,
                    "OrderState.initMarginChange",
                )?)
            }
            6 => {
                s.maint_margin_change = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.maintMarginChange")?,
                    "OrderState.maintMarginChange",
                )?)
            }
            7 => {
                s.equity_with_loan_change = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.equityWithLoanChange")?,
                    "OrderState.equityWithLoanChange",
                )?)
            }
            8 => {
                s.init_margin_after = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.initMarginAfter")?,
                    "OrderState.initMarginAfter",
                )?)
            }
            9 => {
                s.maint_margin_after = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.maintMarginAfter")?,
                    "OrderState.maintMarginAfter",
                )?)
            }
            10 => {
                s.equity_with_loan_after = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.equityWithLoanAfter")?,
                    "OrderState.equityWithLoanAfter",
                )?)
            }
            11 => {
                s.commission_and_fees = Some(f64_to_exact_decimal_string(
                    pb_as_f64(v, "OrderState.commissionAndFees")?,
                    "OrderState.commissionAndFees",
                )?)
            }
            14 => {
                s.commission_currency =
                    Some(pb_as_str(v, "OrderState.commissionAndFeesCurrency")?.to_owned())
            }
            30 => s.completed_status = Some(pb_as_str(v, "OrderState.completedStatus")?.to_owned()),
            _ => {}
        }
    }
    Ok(s)
}

/// Strictly decode one `v226..228` TWS protobuf inbound payload (`[u32_be wire_msg_id][protobuf]`).
pub fn decode_v228(payload: &[u8]) -> Result<TwsMessage, DecodeError> {
    if payload.len() < 4 {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            "TWS v228 frame shorter than 4-byte wire message ID",
        ));
    }
    let wire_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let Some(canonical_id) = wire_id.checked_sub(PROTOBUF_MSG_ID_OFFSET) else {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected wire_msg_id > {PROTOBUF_MSG_ID_OFFSET}, got {wire_id}"),
        ));
    };
    if canonical_id == 0 {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            "invalid canonical_id 0 in TWS v228 frame",
        ));
    }
    let body = &payload[4..];
    match canonical_id {
        15 => {
            let mut accounts = Vec::new();
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    for acct in pb_as_str(v, "ManagedAccounts.accountsList")?.split(',') {
                        let t = acct.trim();
                        if !t.is_empty() {
                            accounts.push(t.to_owned());
                        }
                    }
                }
            }
            Ok(TwsMessage::ManagedAccounts { accounts })
        }
        9 => {
            let mut order_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    order_id = Some(pb_as_i32(v, "NextValidId.orderId")?);
                }
            }
            Ok(TwsMessage::NextValidId {
                order_id: order_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "NextValidId missing orderId")
                })?,
            })
        }
        4 => {
            let mut id = None;
            let mut error_time = None;
            let mut error_code = None;
            let mut error_msg = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => id = Some(pb_as_i32(v, "ErrorMessage.id")?),
                    2 => error_time = Some(pb_as_i64(v, "ErrorMessage.errorTime")?),
                    3 => error_code = Some(pb_as_i32(v, "ErrorMessage.errorCode")?),
                    4 => error_msg = Some(pb_as_str(v, "ErrorMessage.errorMsg")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::ErrorMessage {
                id,
                error_time,
                error_code,
                error_msg,
            })
        }
        1 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut price = None;
            let mut size = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickPrice.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickPrice.tickType")?),
                    3 => {
                        let d = pb_as_f64(v, "TickPrice.price")?;
                        price = Some(f64_to_exact_decimal_string(d, "TickPrice.price")?);
                    }
                    4 => size = Some(pb_as_str(v, "TickPrice.size")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::TickPrice {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickPrice missing reqId"))?,
                tick_type: tick_type
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickPrice missing tickType"))?,
                price,
                size,
            })
        }
        2 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut size = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickSize.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickSize.tickType")?),
                    3 => size = Some(pb_as_str(v, "TickSize.size")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::TickSize {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickSize missing reqId"))?,
                tick_type: tick_type
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickSize missing tickType"))?,
                size,
            })
        }
        45 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut value = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickGeneric.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickGeneric.tickType")?),
                    3 => {
                        let d = pb_as_f64(v, "TickGeneric.value")?;
                        value = Some(f64_to_exact_decimal_string(d, "TickGeneric.value")?);
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::TickGeneric {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickGeneric missing reqId"))?,
                tick_type: tick_type.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "TickGeneric missing tickType")
                })?,
                value,
            })
        }
        46 => {
            let mut req_id = None;
            let mut tick_type = None;
            let mut value = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "TickString.reqId")?),
                    2 => tick_type = Some(pb_as_i32(v, "TickString.tickType")?),
                    3 => value = Some(pb_as_str(v, "TickString.value")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::TickString {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "TickString missing reqId"))?,
                tick_type: tick_type.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "TickString missing tickType")
                })?,
                value,
            })
        }
        57 => {
            let mut req_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "TickSnapshotEnd.reqId")?);
                }
            }
            Ok(TwsMessage::TickSnapshotEnd {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "TickSnapshotEnd missing reqId")
                })?,
            })
        }
        58 => {
            let mut req_id = None;
            let mut mdt = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "MarketDataType.reqId")?),
                    2 => mdt = Some(pb_as_i32(v, "MarketDataType.marketDataType")?),
                    _ => {}
                }
            }
            Ok(TwsMessage::MarketDataType {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "MarketDataType missing reqId")
                })?,
                market_data_type: MarketDataType::from_i32(mdt.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "MarketDataType missing marketDataType")
                })?)?,
            })
        }
        12 | 13 => {
            let mut req_id = None;
            let mut position = None;
            let mut operation = None;
            let mut side = None;
            let mut price = None;
            let mut size = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "MarketDepth.reqId")?),
                    2 => {
                        for (df, dv) in parse_proto_fields(pb_as_bytes(v, "MarketDepth.data")?)? {
                            match df {
                                1 => position = Some(pb_as_i32(dv, "MarketDepthData.position")?),
                                2 => operation = Some(pb_as_i32(dv, "MarketDepthData.operation")?),
                                3 => side = Some(pb_as_i32(dv, "MarketDepthData.side")?),
                                4 => {
                                    let d = pb_as_f64(dv, "MarketDepthData.price")?;
                                    price = Some(f64_to_exact_decimal_string(
                                        d,
                                        "MarketDepthData.price",
                                    )?);
                                }
                                5 => size = Some(pb_as_str(dv, "MarketDepthData.size")?.to_owned()),
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::MarketDepth {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "MarketDepth missing reqId"))?,
                is_l2: canonical_id == 13,
                position,
                operation,
                side,
                price,
                size,
            })
        }
        3 => {
            let mut order_id = None;
            let mut status = None;
            let mut filled = None;
            let mut remaining = None;
            let mut avg_fill_price = None;
            let mut perm_id = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => order_id = Some(pb_as_i32(v, "OrderStatus.orderId")?),
                    2 => status = Some(pb_as_str(v, "OrderStatus.status")?.to_owned()),
                    3 => filled = Some(pb_as_str(v, "OrderStatus.filled")?.to_owned()),
                    4 => remaining = Some(pb_as_str(v, "OrderStatus.remaining")?.to_owned()),
                    5 => {
                        let d = pb_as_f64(v, "OrderStatus.avgFillPrice")?;
                        avg_fill_price =
                            Some(f64_to_exact_decimal_string(d, "OrderStatus.avgFillPrice")?);
                    }
                    6 => perm_id = Some(pb_as_i64(v, "OrderStatus.permId")?),
                    _ => {}
                }
            }
            Ok(TwsMessage::OrderStatus {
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
            let mut contract = ContractSpec::default();
            let mut order = OrderMsg::default();
            let mut order_state = OrderStateMsg::default();
            for (f, v) in parse_proto_fields(body)? {
                let field = if canonical_id == 101 { f + 1 } else { f };
                match field {
                    1 => order_id = Some(pb_as_i32(v, "OpenOrder.orderId")?),
                    2 => contract = decode_contract_proto(pb_as_bytes(v, "OpenOrder.contract")?)?,
                    3 => order = decode_order_proto(pb_as_bytes(v, "OpenOrder.order")?)?,
                    4 => {
                        order_state =
                            decode_order_state_proto(pb_as_bytes(v, "OpenOrder.orderState")?)?
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::OpenOrder(Box::new(OpenOrderMsg {
                order_id,
                contract,
                order,
                order_state,
                is_completed: canonical_id == 101,
            })))
        }
        6 => {
            let mut key = None;
            let mut value = None;
            let mut currency = None;
            let mut account = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => key = Some(pb_as_str(v, "AccountValue.key")?.to_owned()),
                    2 => value = Some(pb_as_str(v, "AccountValue.value")?.to_owned()),
                    3 => currency = Some(pb_as_str(v, "AccountValue.currency")?.to_owned()),
                    4 => account = Some(pb_as_str(v, "AccountValue.accountName")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::AccountValue {
                key,
                value,
                currency,
                account,
            })
        }
        7 => {
            let mut account = None;
            let mut contract = ContractSpec::default();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => {
                        contract =
                            decode_contract_proto(pb_as_bytes(v, "PortfolioValue.contract")?)?
                    }
                    8 => account = Some(pb_as_str(v, "PortfolioValue.accountName")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::PortfolioValue { account, contract })
        }
        8 => {
            let mut timestamp = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    timestamp = Some(pb_as_str(v, "AccountUpdateTime.timeStamp")?.to_owned());
                }
            }
            Ok(TwsMessage::AccountUpdateTime { timestamp })
        }
        10 | 18 => {
            let mut req_id = None;
            let mut contract = ContractSpec::default();
            let mut min_tick = None;
            let mut details = Box::<ContractDetails>::default();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "ContractData.reqId")?),
                    2 => {
                        contract = decode_contract_proto(pb_as_bytes(v, "ContractData.contract")?)?
                    }
                    3 => {
                        for (df, dv) in
                            parse_proto_fields(pb_as_bytes(v, "ContractData.contractDetails")?)?
                        {
                            match df {
                                5 => {
                                    details.price_magnifier =
                                        Some(pb_as_i32(dv, "ContractDetails.priceMagnifier")?)
                                }
                                6 => {
                                    details.under_con_id =
                                        Some(pb_as_i32(dv, "ContractDetails.underConId")?)
                                }
                                12 | 13 | 14 | 19 | 20 | 59 | 60 | 61 | 65 => {
                                    let text = pb_as_str(dv, "ContractDetails")?;
                                    if text.trim().is_empty() {
                                        continue;
                                    }
                                    let field = match df {
                                        12 => &mut details.time_zone,
                                        13 => &mut details.trading_hours,
                                        14 => &mut details.liquid_hours,
                                        19 => &mut details.under_symbol,
                                        20 => &mut details.under_sec_type,
                                        59 => &mut details.topic,
                                        60 => &mut details.description,
                                        61 => &mut details.question,
                                        65 => &mut details.settlement_method,
                                        _ => unreachable!(),
                                    };
                                    *field = Some(text.to_owned());
                                }
                                2 => match dv {
                                    ProtoVal::Fixed64(bits) => {
                                        min_tick = Some(f64_to_exact_decimal_string(
                                            f64::from_bits(bits),
                                            "ContractDetails.minTick",
                                        )?);
                                    }
                                    ProtoVal::Bytes(b) => {
                                        min_tick = Some(proto_utf8("tws", b)?);
                                    }
                                    ProtoVal::Varint(_) | ProtoVal::Fixed32 => {}
                                },
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::ContractData {
                req_id: req_id
                    .ok_or_else(|| DecodeError::new(ORIGIN, "tws", "ContractData missing reqId"))?,
                contract,
                min_tick,
                details,
            })
        }
        11 => {
            let mut msg = ExecutionDetailsMsg::default();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => msg.req_id = Some(pb_as_i32(v, "ExecutionDetails.reqId")?),
                    2 => {
                        msg.contract =
                            decode_contract_proto(pb_as_bytes(v, "ExecutionDetails.contract")?)?
                    }
                    3 => {
                        for (ef, ev) in
                            parse_proto_fields(pb_as_bytes(v, "ExecutionDetails.execution")?)?
                        {
                            match ef {
                                1 => msg.order_id = Some(pb_as_i32(ev, "Execution.orderId")?),
                                2 => {
                                    msg.exec_id =
                                        Some(pb_as_str(ev, "Execution.execId")?.to_owned())
                                }
                                3 => msg.time = Some(pb_as_str(ev, "Execution.time")?.to_owned()),
                                4 => {
                                    msg.account =
                                        Some(pb_as_str(ev, "Execution.acctNumber")?.to_owned())
                                }
                                5 => {
                                    msg.exec_exchange =
                                        Some(pb_as_str(ev, "Execution.exchange")?.to_owned())
                                }
                                6 => msg.side = Some(pb_as_str(ev, "Execution.side")?.to_owned()),
                                7 => {
                                    msg.shares = Some(pb_as_str(ev, "Execution.shares")?.to_owned())
                                }
                                8 => {
                                    let d = pb_as_f64(ev, "Execution.price")?;
                                    msg.price =
                                        Some(f64_to_exact_decimal_string(d, "Execution.price")?);
                                }
                                9 => msg.perm_id = Some(pb_as_i64(ev, "Execution.permId")?),
                                10 => msg.client_id = Some(pb_as_i32(ev, "Execution.clientId")?),
                                12 => {
                                    msg.cum_qty =
                                        Some(pb_as_str(ev, "Execution.cumQty")?.to_owned())
                                }
                                13 => {
                                    let d = pb_as_f64(ev, "Execution.avgPrice")?;
                                    msg.avg_price =
                                        Some(f64_to_exact_decimal_string(d, "Execution.avgPrice")?);
                                }
                                14 => {
                                    msg.order_ref =
                                        Some(pb_as_str(ev, "Execution.orderRef")?.to_owned())
                                }
                                18 => {
                                    msg.last_liquidity =
                                        Some(pb_as_i32(ev, "Execution.lastLiquidity")?)
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::ExecutionDetails(Box::new(msg)))
        }
        59 => {
            let mut exec_id = None;
            let mut commission_and_fees = None;
            let mut currency = None;
            let mut realized_pnl = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => exec_id = Some(pb_as_str(v, "CommissionAndFeesReport.execId")?.to_owned()),
                    2 => {
                        let d = pb_as_f64(v, "CommissionAndFeesReport.commissionAndFees")?;
                        commission_and_fees = Some(f64_to_exact_decimal_string(
                            d,
                            "CommissionAndFeesReport.commissionAndFees",
                        )?);
                    }
                    3 => {
                        currency =
                            Some(pb_as_str(v, "CommissionAndFeesReport.currency")?.to_owned())
                    }
                    4 => {
                        let d = pb_as_f64(v, "CommissionAndFeesReport.realizedPNL")?;
                        realized_pnl = Some(f64_to_exact_decimal_string(
                            d,
                            "CommissionAndFeesReport.realizedPNL",
                        )?);
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::CommissionReport {
                exec_id,
                commission_and_fees,
                currency,
                realized_pnl,
            })
        }
        61 => {
            let mut account = None;
            let mut contract = ContractSpec::default();
            let mut position = None;
            let mut avg_cost = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => account = Some(pb_as_str(v, "Position.account")?.to_owned()),
                    2 => contract = decode_contract_proto(pb_as_bytes(v, "Position.contract")?)?,
                    3 => position = Some(pb_as_str(v, "Position.position")?.to_owned()),
                    4 => {
                        let d = pb_as_f64(v, "Position.avgCost")?;
                        avg_cost = Some(f64_to_exact_decimal_string(d, "Position.avgCost")?);
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::Position {
                account,
                contract,
                position,
                avg_cost,
            })
        }
        62 => {
            let _ = parse_proto_fields(body)?;
            Ok(TwsMessage::PositionEnd)
        }
        53 => {
            let _ = parse_proto_fields(body)?;
            Ok(TwsMessage::OpenOrdersEnd)
        }
        102 => {
            let _ = parse_proto_fields(body)?;
            Ok(TwsMessage::CompletedOrdersEnd)
        }
        63 => {
            let mut req_id = None;
            let mut account = None;
            let mut tag = None;
            let mut value = None;
            let mut currency = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "AccountSummary.reqId")?),
                    2 => account = Some(pb_as_str(v, "AccountSummary.account")?.to_owned()),
                    3 => tag = Some(pb_as_str(v, "AccountSummary.tag")?.to_owned()),
                    4 => value = Some(pb_as_str(v, "AccountSummary.value")?.to_owned()),
                    5 => currency = Some(pb_as_str(v, "AccountSummary.currency")?.to_owned()),
                    _ => {}
                }
            }
            Ok(TwsMessage::AccountSummary {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "AccountSummary missing reqId")
                })?,
                account,
                tag,
                value,
                currency,
            })
        }
        64 => {
            let mut req_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "AccountSummaryEnd.reqId")?);
                }
            }
            Ok(TwsMessage::AccountSummaryEnd {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "AccountSummaryEnd missing reqId")
                })?,
            })
        }
        52 => {
            let mut req_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "ContractDataEnd.reqId")?);
                }
            }
            Ok(TwsMessage::ContractDataEnd {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "ContractDataEnd missing reqId")
                })?,
            })
        }
        54 => {
            let mut account_name = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    account_name = Some(pb_as_str(v, "AccountDataEnd.accountName")?.to_owned());
                }
            }
            Ok(TwsMessage::AccountDataEnd { account_name })
        }
        55 => {
            let mut req_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "ExecutionDetailsEnd.reqId")?);
                }
            }
            Ok(TwsMessage::ExecutionDetailsEnd {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "ExecutionDetailsEnd missing reqId")
                })?,
            })
        }
        75 => {
            let mut req_id = None;
            let mut exchange = None;
            let mut underlying_con_id = None;
            let mut trading_class = None;
            let mut multiplier = None;
            let mut expirations = Vec::new();
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "SecDefOptParameter.reqId")?),
                    2 => exchange = Some(pb_as_str(v, "SecDefOptParameter.exchange")?.to_owned()),
                    3 => {
                        underlying_con_id =
                            Some(pb_as_i32(v, "SecDefOptParameter.underlyingConId")?)
                    }
                    4 => {
                        trading_class =
                            Some(pb_as_str(v, "SecDefOptParameter.tradingClass")?.to_owned())
                    }
                    5 => multiplier = Some(pb_as_str(v, "SecDefOptParameter.multiplier")?.to_owned()),
                    6 => {
                        expirations.push(pb_as_str(v, "SecDefOptParameter.expirations")?.to_owned())
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::SecDefOptParameter {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "SecDefOptParameter missing reqId")
                })?,
                exchange,
                underlying_con_id,
                trading_class,
                multiplier,
                expirations,
            })
        }
        76 => {
            let mut req_id = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    req_id = Some(pb_as_i32(v, "SecDefOptParameterEnd.reqId")?);
                }
            }
            Ok(TwsMessage::SecDefOptParameterEnd {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "SecDefOptParameterEnd missing reqId")
                })?,
            })
        }
        49 => {
            let mut current_time = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    current_time = Some(pb_as_i64(v, "CurrentTime.currentTime")?);
                }
            }
            Ok(TwsMessage::CurrentTime { current_time })
        }
        109 => {
            let mut current_time_in_millis = None;
            for (f, v) in parse_proto_fields(body)? {
                if f == 1 {
                    current_time_in_millis =
                        Some(pb_as_i64(v, "CurrentTimeInMillis.currentTimeInMillis")?);
                }
            }
            Ok(TwsMessage::CurrentTimeInMillis {
                current_time_in_millis,
            })
        }
        110 => {
            let mut req_id = None;
            let mut read_only_api = None;
            for (f, v) in parse_proto_fields(body)? {
                match f {
                    1 => req_id = Some(pb_as_i32(v, "ConfigResponse.reqId")?),
                    2 => {
                        for (cf, cv) in parse_proto_fields(pb_as_bytes(v, "ConfigResponse.api")?)? {
                            if cf == 1 {
                                for (sf, sv) in
                                    parse_proto_fields(pb_as_bytes(cv, "ApiConfig.settings")?)?
                                {
                                    if sf == 1 {
                                        read_only_api =
                                            Some(pb_as_bool(sv, "ApiSettingsConfig.readOnlyApi")?);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Ok(TwsMessage::ConfigResponse {
                req_id: req_id.ok_or_else(|| {
                    DecodeError::new(ORIGIN, "tws", "ConfigResponse missing reqId")
                })?,
                read_only_api,
            })
        }
        other if is_documented_canonical_id(other) => {
            let _ = parse_proto_fields(body)?;
            Ok(TwsMessage::OtherDocumented {
                canonical_id: other,
            })
        }
        unknown => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("unhandled IBKR TWS v228 canonical msg_id {unknown}"),
        )),
    }
}

/// Strictly decode one legacy `v100..187` NUL-delimited ASCII TWS frame.
pub fn decode_v187_text(payload: &[u8]) -> Result<TwsMessage, DecodeError> {
    let fields = split_nul_fields(payload)?;
    if fields.is_empty() {
        return Err(DecodeError::new(
            ORIGIN,
            "tws/v187",
            "empty NUL-delimited TWS text frame",
        ));
    }
    let msg_id = fields[0].parse::<u32>().map_err(|_| {
        DecodeError::new(
            ORIGIN,
            "tws/v187",
            format!("non-numeric TWS text msgId {:?}", fields[0]),
        )
    })?;
    match msg_id {
        15 => {
            if fields.len() < 3 {
                return Err(DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    "ManagedAccounts text frame truncated",
                ));
            }
            let accounts = fields[2]
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect();
            Ok(TwsMessage::ManagedAccounts { accounts })
        }
        9 => {
            if fields.len() < 3 {
                return Err(DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    "NextValidId text frame truncated",
                ));
            }
            let order_id = fields[2].parse::<i32>().map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    format!("invalid NextValidId {:?}", fields[2]),
                )
            })?;
            Ok(TwsMessage::NextValidId { order_id })
        }
        4 => {
            if fields.len() < 5 {
                return Err(DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    "ErrorMessage text frame truncated",
                ));
            }
            let id = fields[2].parse::<i32>().map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    format!("invalid Error.id {:?}", fields[2]),
                )
            })?;
            let error_code = fields[3].parse::<i32>().map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    "tws/v187",
                    format!("invalid Error.code {:?}", fields[3]),
                )
            })?;
            Ok(TwsMessage::ErrorMessage {
                id: Some(id),
                error_time: None,
                error_code: Some(error_code),
                error_msg: Some(fields[4].to_owned()),
            })
        }
        other if is_documented_canonical_id(other) => Ok(TwsMessage::OtherDocumented {
            canonical_id: other,
        }),
        unknown => Err(DecodeError::new(
            ORIGIN,
            "tws/v187",
            format!("unhandled IBKR TWS v187 msg_id {unknown}"),
        )),
    }
}

/// Inspect the 4-byte message ID and control fields of a TWS v228 frame for the live worker.
pub fn inspect_control(payload: &[u8]) -> Result<TwsControl, DecodeError> {
    if payload.len() < 4 {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            "TWS frame shorter than 4 bytes",
        ));
    }
    let wire_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    match decode_v228(payload)? {
        TwsMessage::NextValidId { order_id } => {
            let oid = u64::try_from(order_id).map_err(|_| {
                DecodeError::new(ORIGIN, "tws", format!("negative NextValidId {order_id}"))
            })?;
            Ok(TwsControl::NextValidId(oid))
        }
        TwsMessage::ManagedAccounts { accounts } => {
            Ok(TwsControl::ManagedAccounts(accounts.join(",")))
        }
        TwsMessage::AccountSummaryEnd { req_id } => {
            let rid = u64::try_from(req_id).map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    "tws",
                    format!("negative AccountSummaryEnd {req_id}"),
                )
            })?;
            Ok(TwsControl::AccountSummaryEnd(rid))
        }
        TwsMessage::PositionEnd => Ok(TwsControl::PositionEnd),
        TwsMessage::ErrorMessage {
            error_code,
            error_msg,
            ..
        } => {
            let code = match error_code {
                Some(c) if c >= 0 => u64::try_from(c).expect("non-negative i32 fits u64"),
                _ => 0,
            };
            let mut message = String::new();
            if let Some(m) = error_msg {
                message = m;
            }
            Ok(TwsControl::Error { code, message })
        }
        TwsMessage::TickPrice { .. }
        | TwsMessage::TickSize { .. }
        | TwsMessage::TickString { .. }
        | TwsMessage::TickGeneric { .. }
        | TwsMessage::TickSnapshotEnd { .. }
        | TwsMessage::MarketDataType { .. }
        | TwsMessage::MarketDepth { .. }
        | TwsMessage::OrderStatus { .. }
        | TwsMessage::OpenOrder(_)
        | TwsMessage::AccountValue { .. }
        | TwsMessage::PortfolioValue { .. }
        | TwsMessage::AccountUpdateTime { .. }
        | TwsMessage::AccountDataEnd { .. }
        | TwsMessage::ContractData { .. }
        | TwsMessage::ContractDataEnd { .. }
        | TwsMessage::ExecutionDetails(_)
        | TwsMessage::ExecutionDetailsEnd { .. }
        | TwsMessage::CommissionReport { .. }
        | TwsMessage::Position { .. }
        | TwsMessage::OpenOrdersEnd
        | TwsMessage::CompletedOrdersEnd
        | TwsMessage::AccountSummary { .. }
        | TwsMessage::SecDefOptParameter { .. }
        | TwsMessage::SecDefOptParameterEnd { .. }
        | TwsMessage::CurrentTime { .. }
        | TwsMessage::CurrentTimeInMillis { .. }
        | TwsMessage::ConfigResponse { .. }
        | TwsMessage::OtherDocumented { .. } => Ok(TwsControl::DataMessage(wire_id)),
    }
}

fn listing_agreement(code: &str) -> Agreement {
    Agreement::of(Scoped::of(b"ibkr", code.as_bytes()))
}

fn term_quantity(code: &str) -> Quantity {
    Quantity::of(Scoped::of(b"term", code.as_bytes()))
}

fn param_sym(key: &str, val: &str) -> Param {
    Param {
        quantity: term_quantity(key),
        value: ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(key.as_bytes(), val.as_bytes())),
        },
    }
}

/// Stable native contract coordinate shared with broker-published terms.
/// The contract id is not a local symbol or a product-family id.
pub fn contract_agreement(con_id: i32) -> Agreement {
    Agreement::of(Scoped::of(b"ibkr conid", con_id.to_string().as_bytes()))
}

/// What an execution report states that the postings beside its fill read.
struct Execution<'a> {
    account: &'a str,
    asset: &'a exact::name::Asset,
    listing: &'a Agreement,
    order_id: &'a str,
    exec_id: &'a str,
    side: Side,
    qty: &'a Q,
    price: &'a Q,
    multiplier: Option<&'a Q>,
    last_liquidity: Option<i32>,
    effective_at: Option<&'a UtcInstant>,
}

/// The postings an execution states beside its fill: its principal, the position it moves, and
/// the inputs its commission is charged by.
///
/// TWS states an execution's cash only through the account's balances, so the principal is the
/// execution's own statement read under ForecastEx Rule 401(d) (each party posts the price it
/// entered the contract at, per contract), scaled by the contract's stated multiplier and held to
/// the declared `ibkr.execution_principal`. A contract that states no multiplier states no
/// principal: nothing stands in for it, and the balance it moved stays unexplained. The position
/// posting is held to `ibkr.execution_position`. The commission arrives in its own report
/// (`comm:<execId>`); its inputs are the execution's, with the role the execution states it took.
fn execution_postings(execution: &Execution<'_>) -> Vec<Event> {
    let direction = match execution.side {
        Side::Buy => Q::one(),
        Side::Sell => Q::one().neg(),
    };
    let occurrence_id =
        crate::accounting::identity(&[ORIGIN, execution.account, "fill", execution.exec_id]);
    let mut events = Vec::new();
    if let Some(multiplier) = execution.multiplier {
        let posting_id = format!("fill_p:{}", execution.exec_id);
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: execution.account.to_owned(),
            asset: execution.asset.clone(),
            posting_id: posting_id.clone(),
            amount: direction
                .mul(execution.qty)
                .mul(execution.price)
                .mul(multiplier)
                .neg(),
            kind: "fill_principal".to_owned(),
            effective_at: execution.effective_at.cloned(),
            order: None,
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: execution.account.to_owned(),
            asset: execution.asset.clone(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id,
                    record_id: execution.exec_id.to_owned(),
                    posting_id,
                    kind: "execution_principal".to_owned(),
                    listing: execution.listing.clone(),
                    inputs: vec![
                        ("position_direction".to_owned(), direction.clone()),
                        ("quantity".to_owned(), execution.qty.clone()),
                        ("execution_price".to_owned(), execution.price.clone()),
                        ("multiplier".to_owned(), multiplier.clone()),
                    ],
                    effective_at: execution.effective_at.cloned(),
                    order_id: Some(execution.order_id.to_owned()),
                },
            },
        });
    }
    let position_id = format!("position:{}", execution.exec_id);
    events.push(Event::PositionEvidence {
        origin: ORIGIN.to_owned(),
        account: execution.account.to_owned(),
        fact: view::PositionFact::Posting {
            listing: execution.listing.clone(),
            posting_id: position_id.clone(),
            quantity: execution.qty.mul(&direction),
        },
    });
    events.push(Event::PositionEvidence {
        origin: ORIGIN.to_owned(),
        account: execution.account.to_owned(),
        fact: view::PositionFact::PostingInputs {
            posting: view::PostingInputs {
                occurrence_id,
                record_id: execution.exec_id.to_owned(),
                posting_id: position_id,
                kind: "execution_position".to_owned(),
                listing: execution.listing.clone(),
                inputs: vec![
                    ("quantity".to_owned(), execution.qty.clone()),
                    ("position_direction".to_owned(), direction),
                ],
                effective_at: execution.effective_at.cloned(),
                order_id: Some(execution.order_id.to_owned()),
            },
        },
    });
    // The role IBKR states the execution took: Execution.lastLiquidity, read by IBKR's own
    // `Liquidities` (retained as ibkr_twsapi_1053_01_java_Liquidities): 1 "Added Liquidity" is
    // the maker's, 2 "Removed Liquidity" the taker's. 0 (none), 3 (routed out to another market)
    // and an absent field state no role here; the fee path then decides among the roles the
    // declarations admit by the fee charged.
    let role = match execution.last_liquidity {
        Some(1) => Some(view::TermRole::Maker),
        Some(2) => Some(view::TermRole::Taker),
        Some(_) | None => None,
    };
    events.push(Event::AccountEvidence {
        origin: ORIGIN.to_owned(),
        account: execution.account.to_owned(),
        asset: execution.asset.clone(),
        fact: view::AccountFact::OrderFeeInputs(Box::new(view::OrderFeeInputs {
            occurrence_id,
            record_id: execution.exec_id.to_owned(),
            posting_id: format!("comm:{}", execution.exec_id),
            order_id: execution.order_id.to_owned(),
            listing: execution.listing.clone(),
            role,
            context: Vec::new(),
            quantity: execution.qty.clone(),
            // IBKR states one price, the traded contract's. The quadratic fee prices
            // p(F - p) over the full payout F (exact::fees::raw_quadratic_fee), the same for
            // either side of a binary contract, so the traded side's price stands for the YES
            // side's.
            yes_price: execution.price.clone(),
            outlay_price: execution.price.clone(),
            cumulative_quantity: None,
            cumulative_fee: None,
            effective_at: execution.effective_at.cloned(),
        })),
    });
    events
}

/// An instant TWS states as `yyyymmdd HH:MM:SS <zone>`, in that zone: a contract's last trade
/// time (whose field 4 can also be just a trading day or contract month), or an execution's time.
/// A local time the zone's calendar makes ambiguous or skips states no instant.
pub fn last_trade_instant(value: &str) -> Option<UtcInstant> {
    use chrono::{NaiveDateTime, TimeZone};
    let (local, zone) = value.trim().rsplit_once(' ')?;
    let Ok(zone) = zone.parse::<chrono_tz::Tz>() else {
        return None;
    };
    let Ok(local) = NaiveDateTime::parse_from_str(local.trim(), "%Y%m%d %H:%M:%S") else {
        return None;
    };
    let instant = zone.from_local_datetime(&local).single()?;
    Some(unix_secs_instant(ORIGIN, instant.timestamp()))
}

impl ContractDetails {
    /// Match both native calendars in their declared zone. A coincident
    /// session end alone cannot disambiguate a different contract time.
    fn session_boundary(&self, last: &UtcInstant) -> bool {
        use chrono::{NaiveDateTime, TimeZone};
        let Some(name) = self.time_zone.as_deref() else {
            return false;
        };
        let Ok(zone) = name.parse::<chrono_tz::Tz>() else {
            return false;
        };
        let ends_at_last = |hours: &str| {
            hours.split([';', ',']).any(|span| {
                let Some((_, end)) = span.split_once('-') else {
                    return false;
                };
                let Ok(time) = NaiveDateTime::parse_from_str(end, "%Y%m%d:%H%M") else {
                    return false;
                };
                zone.from_local_datetime(&time)
                    .single()
                    .is_some_and(|instant| {
                        unix_secs_instant(ORIGIN, instant.timestamp()).ticks_ns() == last.ticks_ns()
                    })
            })
        };
        self.trading_hours.as_deref().is_some_and(ends_at_last)
            && self.liquid_hours.as_deref().is_some_and(ends_at_last)
    }
}

/// The question states a measurement instant. The issuer's schedule decides
/// whether that instant is also the end of order entry.
fn question_instant(text: &str) -> Option<UtcInstant> {
    use chrono::{NaiveDateTime, TimeZone};
    let (question, _) = text.split_once('?')?;
    let (_, when) = question.split_once(" on ")?;
    let (when, "CT") = when.rsplit_once(' ')? else {
        return None;
    };
    let (date, at) = when.split_once(" at ")?;
    let (clock, period) = at.split_once(' ')?;
    let local = match clock.split_once(':') {
        Some(_) => format!("{date} {clock} {period}"),
        None => format!("{date} {clock}:00 {period}"),
    };
    let Ok(time) = NaiveDateTime::parse_from_str(&local, "%B %e, %Y %I:%M %p") else {
        return None;
    };
    let instant = chrono_tz::America::Chicago
        .from_local_datetime(&time)
        .single()?;
    Some(unix_secs_instant(ORIGIN, instant.timestamp()))
}

pub(crate) fn question_terms(cid: i32, text: &str) -> Vec<Param> {
    let mut params = vec![Param {
        quantity: term_quantity("question"),
        value: ParamValue::Inline {
            source: Source::of(Scoped::of(
                b"ibkr contract question",
                cid.to_string().as_bytes(),
            )),
            text: exact::text::Text::from_bytes(text.as_bytes()),
        },
    }];
    if let Some(value) = question_instant(text) {
        params.push(Param {
            quantity: term_quantity("question_time"),
            value: ParamValue::Instant { value },
        });
    }
    params
}

fn contract_to_listing_event(
    contract: &ContractSpec,
    min_tick: Option<&str>,
    channel: &str,
) -> Result<Option<Event>, DecodeError> {
    let Some(code) = contract.listing_code() else {
        return Ok(None);
    };
    let mut params = Vec::new();
    if let Some(cid) = contract.con_id {
        if cid > 0 && contract.exchange.as_deref() == Some("FORECASTX") {
            params.push(Param {
                quantity: term_quantity("contract"),
                value: ParamValue::Agreement {
                    agreement: contract_agreement(cid),
                },
            });
        }
        if let Ok(u) = u64::try_from(cid) {
            params.push(Param {
                quantity: term_quantity("con_id"),
                value: ParamValue::Scalar {
                    value: Q::from_u64(u),
                },
            });
        }
    }
    if let Some(ref exch) = contract.exchange {
        if !exch.is_empty() {
            params.push(param_sym("exchange", exch));
        }
    }
    if let Some(ref st) = contract.sec_type {
        if !st.is_empty() {
            params.push(param_sym("sec_type", st));
        }
    }
    if let Some(ref sym) = contract.symbol {
        if !sym.is_empty() {
            params.push(param_sym("symbol", sym));
        }
    }
    if let Some(raw) = &contract.strike {
        let value = parse_q_str(ORIGIN, channel, "Contract.strike", raw)?;
        params.push(Param {
            quantity: term_quantity("strike"),
            value: ParamValue::Scalar { value },
        });
    }
    if let Some(ref right) = contract.right {
        if !right.is_empty() {
            params.push(param_sym("right", right));
        }
    }
    if let Some(ref ccy) = contract.currency {
        if !ccy.is_empty() {
            params.push(Param {
                quantity: term_quantity("quote_currency"),
                value: ParamValue::Asset { asset: asset(ccy) },
            });
        }
    }
    if let Some(ref mult) = contract.multiplier {
        if !mult.is_empty() {
            let mult_q = parse_q_str(ORIGIN, channel, "Contract.multiplier", mult)?;
            if mult_q.is_positive() {
                params.push(Param {
                    quantity: term_quantity("contract_size"),
                    value: ParamValue::Scalar { value: mult_q },
                });
            }
        }
    }
    if let Some(mt) = min_tick {
        if !mt.is_empty() {
            let tick_q = parse_q_str(ORIGIN, channel, "ContractDetails.minTick", mt)?;
            if tick_q.is_positive() {
                params.push(Param {
                    quantity: term_quantity("price_tick"),
                    value: ParamValue::Scalar { value: tick_q },
                });
            }
        }
    }
    Ok(Some(Event::ListingDeclared {
        listing: listing_agreement(&code),
        constituting_source: Source::of(Scoped::of(b"ibkr", b"tws")),
        params,
        legs: Vec::new(),
    }))
}

/// Parse an IBKR UTC execution timestamp (`"YYYYMMDD HH:MM:SS UTC"` or `"YYYYMMDD-HH:MM:SS"`)
/// into an exact [`UtcInstant`].
pub fn parse_ibkr_utc_timestamp(text: &str) -> Option<UtcInstant> {
    let trimmed = text.trim();
    if !trimmed.is_ascii() {
        return None;
    }
    let bytes = trimmed.as_bytes();
    if bytes.len() < 17 {
        return None;
    }
    let sep = bytes[8];
    if sep != b' ' && sep != b'-' {
        return None;
    }
    let y = &trimmed[0..4];
    let mo = &trimmed[4..6];
    let d = &trimmed[6..8];
    let time_part = &trimmed[9..17];
    let rest = trimmed[17..].trim();
    if !rest.is_empty() && rest != "UTC" && rest != "GMT" {
        return None;
    }
    let rfc = format!("{y}-{mo}-{d}T{time_part}Z");
    parse_rfc3339("ibkr", &rfc)
}

fn decode_balance_tag(
    channel: &str,
    acct: String,
    tag: &str,
    value_str: &str,
    currency: &str,
) -> Result<Vec<Event>, DecodeError> {
    if acct.is_empty() || value_str.is_empty() || currency.is_empty() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("IBKR balance tag {tag:?} missing account, value or currency"),
        ));
    }
    let amount = parse_q_str(ORIGIN, channel, tag, value_str)?;
    match tag {
        "AvailableFunds" => Ok(vec![Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: acct,
            asset: asset(currency),
            total_cash: None,
            available: Some(amount),
            hold: None,
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        }]),
        "TotalCashValue" => Ok(vec![Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: acct,
            asset: asset(currency),
            total_cash: Some(amount),
            available: None,
            hold: None,
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        }]),
        "NetLiquidation" => Ok(vec![Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: acct,
            asset: asset(currency),
            total_cash: None,
            available: None,
            hold: None,
            net_liquidation: Some(amount),
            as_of: None,
            includes: None,
            params: Vec::new(),
        }]),
        // These are distinct keeper quantities, neither a public measurement nor
        // another TotalCashValue attestation. BASE remains the keeper's BASE.
        "BuyingPower" | "SettledCash" => Ok(vec![Event::AccountTerms {
            replace_scope: false,
            origin: ORIGIN.to_owned(),
            account: acct,
            scope: Agreement::of(Scoped::of(b"ibkr account currency", currency.as_bytes())),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"ibkr account_summary", tag.as_bytes())),
                value: ParamValue::Scalar { value: amount },
            }],
        }]),
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled IBKR account balance tag {other:?}"),
        )),
    }
}

/// TWS uses orderId=0 on completed/manual orders, including multiple different
/// contracts in a single response. Only permId identifies these across clients.
fn keeper_order_id(
    channel: &str,
    permanent: Option<i64>,
    api: Option<i32>,
    client: Option<i32>,
) -> Result<String, DecodeError> {
    if let Some(id) = permanent.filter(|&id| id > 0) {
        return Ok(format!("perm:{id}"));
    }
    match (api, client) {
        (Some(id), Some(c)) if id != 0 => Ok(format!("api:{c}:{id}")),
        _ => Err(DecodeError::new(
            ORIGIN,
            channel,
            "order lacks permanent or client-scoped identity",
        )),
    }
}

/// The messages an IBKR channel carries, bound by declaration (`"ibkr.<name>"`,
/// [`crate::Codecs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    /// A TWS API v228 session stream: protobuf frames read with the request bindings the
    /// stream's own outbound frames made.
    Tws,
    /// One TWS API v228 protobuf message read on its own, as an order session's replies are.
    TwsMessage,
    /// Flex Web Service XML statements.
    FlexStatement,
}

impl Reader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "tws" => Self::Tws,
            "tws_message" => Self::TwsMessage,
            "flex_statement" => Self::FlexStatement,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Tws => "tws",
            Self::TwsMessage => "tws_message",
            Self::FlexStatement => "flex_statement",
        }
    }
}

/// Decode one IBKR payload as the message its declaration names. A TWS frame read here is read
/// without session state; the session decoder holds the request bindings a live stream needs.
pub(crate) fn read(
    reader: Reader,
    channel: &str,
    account: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    match reader {
        Reader::Tws | Reader::TwsMessage => decode_tws(channel, account, payload),
        Reader::FlexStatement => decode_flex_statement(channel, account, payload),
    }
}

/// Decode one IBKR TWS v228 protobuf frame into canonical [`view::Event`]s.
fn decode_tws(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    match decode_v228(payload)? {
        TwsMessage::AccountSummary {
            account: msg_acct,
            tag,
            value,
            currency,
            ..
        } => {
            let acct = match msg_acct {
                Some(a) if !a.is_empty() => a,
                _ => account.to_owned(),
            };
            let tag_s = tag
                .as_deref()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "AccountSummary missing tag"))?;
            let val_s = value
                .as_deref()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "AccountSummary missing value"))?;
            let ccy_s = currency.as_deref().ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "AccountSummary missing currency")
            })?;
            decode_balance_tag(channel, acct, tag_s, val_s, ccy_s)
        }
        TwsMessage::AccountValue {
            key,
            value,
            currency,
            account: msg_acct,
        } => {
            let acct = match msg_acct {
                Some(a) if !a.is_empty() => a,
                _ => account.to_owned(),
            };
            let key_s = key
                .as_deref()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "AccountValue missing key"))?;
            let val_s = value
                .as_deref()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "AccountValue missing value"))?;
            match key_s {
                "AvailableFunds" | "TotalCashValue" | "NetLiquidation" | "BuyingPower"
                | "SettledCash" => {
                    let ccy_s = currency.as_deref().ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "AccountValue missing currency")
                    })?;
                    decode_balance_tag(channel, acct, key_s, val_s, ccy_s)
                }
                _ => Ok(Vec::new()),
            }
        }
        TwsMessage::ContractData {
            contract,
            min_tick,
            details,
            ..
        } => {
            let Some(mut listing) =
                contract_to_listing_event(&contract, min_tick.as_deref(), channel)?
            else {
                return Ok(Vec::new());
            };
            let Event::ListingDeclared { params, .. } = &mut listing else {
                unreachable!("contract declaration")
            };
            if let Some(value) = contract
                .last_trade_date_or_contract_month
                .as_deref()
                .and_then(last_trade_instant)
            {
                params.push(Param {
                    quantity: term_quantity("broker session boundary"),
                    value: ParamValue::Flag {
                        value: details.session_boundary(&value),
                    },
                });
                params.push(Param {
                    quantity: term_quantity("broker last trade"),
                    value: ParamValue::Instant { value },
                });
            }
            // The contract's expiration date as the contract states it: the date of
            // lastTradeDateOrContractMonth (YYYYMMDD, then its time and zone), in the exchange's
            // own calendar. An observation taken on that date (an index's official close, the
            // release a figure is published in) is bound to this, not to a route's trading time.
            if let Some(date) = contract
                .last_trade_date_or_contract_month
                .as_deref()
                .map(str::trim)
                .and_then(|text| text.get(..8))
                .filter(|date| date.bytes().all(|b| b.is_ascii_digit()))
            {
                let iso = format!("{}-{}-{}", &date[..4], &date[4..6], &date[6..8]);
                params.push(Param {
                    quantity: term_quantity("expiration date"),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"calendar date", iso.as_bytes())),
                    },
                });
            }
            for (field, text) in [
                ("under_symbol", details.under_symbol.as_deref()),
                ("under_sec_type", details.under_sec_type.as_deref()),
                ("settlement_method", details.settlement_method.as_deref()),
                ("event_topic", details.topic.as_deref()),
                ("event_description", details.description.as_deref()),
            ] {
                if let Some(value) = text {
                    params.push(param_sym(field, value));
                }
            }
            if let Some(scale) = details.price_magnifier {
                params.push(Param {
                    quantity: term_quantity("price_magnifier"),
                    value: ParamValue::Scalar {
                        value: parse_q_str(ORIGIN, channel, "priceMagnifier", &scale.to_string())?,
                    },
                });
            }
            if let Some(id) = details.under_con_id.filter(|id| *id > 0) {
                params.push(Param {
                    quantity: term_quantity("underlying_conid"),
                    value: ParamValue::Scalar {
                        value: Q::from_u64(u64::from(id.unsigned_abs())),
                    },
                });
                // The identity of the thing measured is independent of
                // the currency in which the option premium is paid.
                let basis: Option<&[u8]> = if details.question.is_some()
                    || details.topic.is_some()
                    || details.description.is_some()
                    || contract.exchange.as_deref() == Some("FORECASTX")
                {
                    Some(b"ibkr event measurement")
                } else if details.under_sec_type.is_some()
                    && contract.right.as_ref().is_some_and(|r| !r.is_empty())
                {
                    Some(b"ibkr underlier price")
                } else {
                    None
                };
                if let (Some(registry), Some(_)) = (basis, &contract.strike) {
                    params.push(Param {
                        quantity: term_quantity("strike_unit"),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(registry, id.to_string().as_bytes())),
                        },
                    });
                }
            }
            let mut related = Vec::new();
            if let (Some(cid), Some(text)) =
                (contract.con_id.filter(|id| *id > 0), details.question)
            {
                if !params
                    .iter()
                    .any(|p| p.quantity == term_quantity("contract"))
                {
                    params.push(Param {
                        quantity: term_quantity("contract"),
                        value: ParamValue::Agreement {
                            agreement: contract_agreement(cid),
                        },
                    });
                }
                related.push(Event::AgreementTerms {
                    agreement: contract_agreement(cid),
                    params: question_terms(cid, &text),
                });
            }
            related.insert(0, listing);
            Ok(related)
        }
        TwsMessage::OpenOrder(oo_box) => {
            let OpenOrderMsg {
                order_id,
                contract,
                order,
                order_state,
                is_completed,
            } = *oo_box;
            let mut evs = Vec::new();
            if let Some(ev) = contract_to_listing_event(&contract, None, channel)? {
                evs.push(ev);
            }
            // `whatIf` previews declare contract terms + keeper-attested funding/margin parameters
            // without creating a live order record.
            if order.what_if {
                if let Some(code) = contract.listing_code() {
                    let mut margin_params = Vec::new();
                    for (raw_opt, param_key) in [
                        (
                            order_state.init_margin_change.as_deref(),
                            b"whatif_init_margin_change".as_slice(),
                        ),
                        (
                            order_state.maint_margin_change.as_deref(),
                            b"whatif_maint_margin_change".as_slice(),
                        ),
                        (
                            order_state.equity_with_loan_change.as_deref(),
                            b"whatif_equity_with_loan_change".as_slice(),
                        ),
                        (
                            order_state.commission_and_fees.as_deref(),
                            b"whatif_commission_and_fees".as_slice(),
                        ),
                    ] {
                        if let Some(s) = raw_opt {
                            if !s.is_empty() && !is_ibkr_unset_sentinel(s) {
                                if let Ok(q) = parse_q_str(ORIGIN, channel, "whatIf", s) {
                                    margin_params.push(Param {
                                        quantity: Quantity::of(Scoped::of(b"term", param_key)),
                                        value: ParamValue::Scalar { value: q },
                                    });
                                }
                            }
                        }
                    }
                    if !margin_params.is_empty() {
                        let whatif_acct = match order.account.as_deref() {
                            Some(a) if !a.is_empty() => a.to_owned(),
                            _ => account.to_owned(),
                        };
                        evs.push(Event::AccountTerms {
                            replace_scope: false,
                            origin: ORIGIN.to_owned(),
                            account: whatif_acct,
                            scope: listing_agreement(&code),
                            params: margin_params,
                        });
                    }
                }
                return Ok(evs);
            }
            let api_id = order_id.or(order.order_id);
            let oid = keeper_order_id(channel, order.perm_id, api_id, order.client_id)?;
            let acct = match order.account {
                Some(a) if !a.is_empty() => a,
                _ => account.to_owned(),
            };
            let code = contract.listing_code().ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "OpenOrder missing contract identifier")
            })?;
            let side = match order.action.as_deref() {
                Some(a) => OrderAction::from_str_strict(a)?.to_side(),
                None => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "OpenOrder missing action",
                    ))
                }
            };
            let qty = match order.total_quantity.as_deref() {
                Some(q) => parse_q_str(ORIGIN, channel, "Order.totalQuantity", q)?,
                None => Q::zero(),
            };
            let limit = match order.limit_price.as_deref() {
                Some(p) => parse_q_str(ORIGIN, channel, "Order.lmtPrice", p)?,
                None => Q::zero(),
            };
            let status = match order_state.status.or(order_state.completed_status) {
                Some(s) => s,
                None => "Submitted".to_owned(),
            };
            let terminal = is_completed
                || matches!(
                    status.as_str(),
                    "Filled" | "Cancelled" | "ApiCancelled" | "Inactive"
                );
            let mut client_order_id = String::new();
            if let Some(r) = order.order_ref {
                client_order_id = r;
            }
            let ccy = match contract.currency.as_deref() {
                Some(c) if !c.is_empty() => asset(c),
                _ => usd_asset(),
            };
            if !terminal {
                if let (Some(api_client), Some(id)) =
                    (order.client_id, api_id.filter(|id| *id != 0))
                {
                    evs.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: acct.clone(),
                        asset: ccy.clone(),
                        fact: view::AccountFact::OrderAddress {
                            order_id: oid.clone(),
                            api_client: api_client.to_string(),
                            address: id.to_string(),
                        },
                    });
                }
            }
            evs.push(Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: acct,
                asset: ccy,
                listing: listing_agreement(&code),
                order_id: oid,
                client_order_id,
                side,
                intent: OrderIntent::from_two_way_side(side),
                limit,
                qty,
                filled: None,
                terminal,
                status,
            });
            Ok(evs)
        }
        TwsMessage::OrderStatus {
            order_id,
            status,
            filled,
            remaining,
            avg_fill_price,
            perm_id,
        } => {
            let oid = keeper_order_id(channel, perm_id, order_id, None)?;
            let status_s = status
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "OrderStatus missing status"))?;
            let filled_q = match filled.as_deref() {
                Some(s) if !s.is_empty() => {
                    Some(parse_q_str(ORIGIN, channel, "OrderStatus.filled", s)?)
                }
                _ => None,
            };
            let rem_q = match remaining.as_deref() {
                Some(s) if !s.is_empty() => {
                    Some(parse_q_str(ORIGIN, channel, "OrderStatus.remaining", s)?)
                }
                _ => None,
            };
            let qty = match (&filled_q, &rem_q) {
                (Some(f), Some(r)) => f.add(r),
                (Some(f), None) => f.clone(),
                (None, Some(r)) => r.clone(),
                (None, None) => Q::zero(),
            };
            let limit = match avg_fill_price.as_deref() {
                Some(p) if !p.is_empty() => {
                    parse_q_str(ORIGIN, channel, "OrderStatus.avgFillPrice", p)?
                }
                _ => Q::zero(),
            };
            let terminal = matches!(
                status_s.as_str(),
                "Filled" | "Cancelled" | "ApiCancelled" | "Inactive"
            );
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                listing: listing_agreement(""),
                order_id: oid,
                client_order_id: String::new(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit,
                qty,
                filled: filled_q,
                terminal,
                status: status_s,
            }])
        }
        TwsMessage::ExecutionDetails(exec_box) => {
            let exec = *exec_box;
            let mut evs = Vec::new();
            if let Some(ev) = contract_to_listing_event(&exec.contract, None, channel)? {
                evs.push(ev);
            }
            let code = exec.contract.listing_code().ok_or_else(|| {
                DecodeError::new(
                    ORIGIN,
                    channel,
                    "ExecutionDetails missing contract identifier",
                )
            })?;
            let exec_id = exec.exec_id.ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "ExecutionDetails missing execId")
            })?;
            let order_id = keeper_order_id(channel, exec.perm_id, exec.order_id, exec.client_id)?;
            let acct = match exec.account {
                Some(a) if !a.is_empty() => a,
                _ => account.to_owned(),
            };
            let side_s = exec.side.as_deref().ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "ExecutionDetails missing side")
            })?;
            let side = OrderAction::from_str_strict(side_s)?.to_side();
            let shares_s = exec.shares.as_deref().ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "ExecutionDetails missing shares")
            })?;
            let qty = parse_q_str(ORIGIN, channel, "Execution.shares", shares_s)?;
            let price_s = exec.price.as_deref().ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "ExecutionDetails missing price")
            })?;
            let price = parse_q_str(ORIGIN, channel, "Execution.price", price_s)?;
            // The venue's clock for the execution, in UTC or in the zone the session states it in
            // ("20261213 22:39:43 US/Central").
            let effective_at = exec
                .time
                .as_deref()
                .and_then(|time| parse_ibkr_utc_timestamp(time).or_else(|| last_trade_instant(time)));
            let multiplier = match exec.contract.multiplier.as_deref() {
                Some(stated) => Some(parse_q_str(ORIGIN, channel, "Contract.multiplier", stated)?),
                None => None,
            };
            let ccy = match exec.contract.currency.as_deref() {
                Some(c) if !c.is_empty() => asset(c),
                _ => usd_asset(),
            };
            let listing = listing_agreement(&code);
            evs.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: acct.clone(),
                asset: ccy.clone(),
                fact: view::AccountFact::SeparateCommission {
                    trade_id: exec_id.clone(),
                    posting_id: format!("comm:{exec_id}"),
                },
            });
            evs.push(Event::Fill {
                origin: ORIGIN.to_owned(),
                account: acct.clone(),
                asset: ccy.clone(),
                listing: listing.clone(),
                order_id: order_id.clone(),
                trade_id: exec_id.clone(),
                side,
                intent: OrderIntent::from_two_way_side(side),
                price: price.clone(),
                qty: qty.clone(),
                fee: Q::zero(),
            });
            evs.extend(execution_postings(&Execution {
                account: &acct,
                asset: &ccy,
                listing: &listing,
                order_id: &order_id,
                exec_id: &exec_id,
                side,
                qty: &qty,
                price: &price,
                multiplier: multiplier.as_ref(),
                last_liquidity: exec.last_liquidity,
                effective_at: effective_at.as_ref(),
            }));
            Ok(evs)
        }
        TwsMessage::CommissionReport {
            exec_id,
            commission_and_fees,
            currency,
            ..
        } => {
            let eid = exec_id.ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "CommissionReport missing execId")
            })?;
            let comm_s = commission_and_fees.as_deref().ok_or_else(|| {
                DecodeError::new(
                    ORIGIN,
                    channel,
                    "CommissionReport missing commissionAndFees",
                )
            })?;
            let comm = parse_q_str(
                ORIGIN,
                channel,
                "CommissionReport.commissionAndFees",
                comm_s,
            )?;
            let ccy = match currency.as_deref() {
                Some(c) if !c.is_empty() => asset(c),
                _ => usd_asset(),
            };
            Ok(vec![
                Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: ccy.clone(),
                    fact: view::AccountFact::SeparateCommission {
                        trade_id: eid.clone(),
                        posting_id: format!("comm:{eid}"),
                    },
                },
                Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: ccy,
                    posting_id: format!("comm:{eid}"),
                    amount: comm.neg(),
                    kind: "commission".to_owned(),
                    effective_at: None,
                    order: None,
                },
            ])
        }
        TwsMessage::Position {
            account: msg_acct,
            contract,
            position,
            avg_cost,
        } => {
            let mut evs = Vec::new();
            if let Some(ev) = contract_to_listing_event(&contract, None, channel)? {
                evs.push(ev);
            }
            if let (Some(code), Some(pos_s)) = (contract.listing_code(), position.as_deref()) {
                let acct = match msg_acct {
                    Some(a) if !a.is_empty() => a,
                    _ => account.to_owned(),
                };
                let qty = parse_q_str(ORIGIN, channel, "Position.position", pos_s)?;
                let cost_basis = match avg_cost.as_deref() {
                    Some(c) if !c.is_empty() && !is_ibkr_unset_sentinel(c) => {
                        Some(parse_q_str(ORIGIN, channel, "Position.avgCost", c)?)
                    }
                    _ => None,
                };
                let ccy = match contract.currency.as_deref() {
                    Some(c) if !c.is_empty() => Some(asset(c)),
                    _ => None,
                };
                evs.push(Event::PositionAttested {
                    origin: ORIGIN.to_owned(),
                    account: acct,
                    asset: ccy,
                    listing: listing_agreement(&code),
                    qty,
                    cost_basis,
                    realized_pnl: None,
                    unrealized_pnl: None,
                });
            }
            Ok(evs)
        }
        TwsMessage::CurrentTime {
            current_time: Some(secs),
        } => Ok(vec![Event::ClockReading {
            authority: Party::of(Scoped::of(b"party", b"ibkr")),
            server_utc: unix_secs_instant("ibkr", secs),
            offset_ns: None,
            uncertainty_ns: None,
        }]),
        TwsMessage::CurrentTimeInMillis {
            current_time_in_millis: Some(ms),
        } => Ok(vec![Event::ClockReading {
            authority: Party::of(Scoped::of(b"party", b"ibkr")),
            server_utc: unix_millis_instant("ibkr", ms),
            offset_ns: None,
            uncertainty_ns: None,
        }]),
        TwsMessage::ManagedAccounts { .. }
        | TwsMessage::NextValidId { .. }
        | TwsMessage::ErrorMessage { .. }
        | TwsMessage::TickPrice { .. }
        | TwsMessage::TickSize { .. }
        | TwsMessage::TickString { .. }
        | TwsMessage::TickGeneric { .. }
        | TwsMessage::TickSnapshotEnd { .. }
        | TwsMessage::MarketDataType { .. }
        | TwsMessage::MarketDepth { .. }
        | TwsMessage::PortfolioValue { .. }
        | TwsMessage::AccountUpdateTime { .. }
        | TwsMessage::AccountDataEnd { .. }
        | TwsMessage::ContractDataEnd { .. }
        | TwsMessage::ExecutionDetailsEnd { .. }
        | TwsMessage::PositionEnd
        | TwsMessage::OpenOrdersEnd
        | TwsMessage::CompletedOrdersEnd
        | TwsMessage::AccountSummaryEnd { .. }
        | TwsMessage::SecDefOptParameter { .. }
        | TwsMessage::SecDefOptParameterEnd { .. }
        | TwsMessage::CurrentTime { current_time: None }
        | TwsMessage::CurrentTimeInMillis {
            current_time_in_millis: None,
        }
        | TwsMessage::ConfigResponse { .. }
        | TwsMessage::OtherDocumented { .. } => Ok(Vec::new()),
    }
}

/// Returns `true` when an IBKR string represents `UNSET_DOUBLE` (`1.7976931348623157e308`) or
/// `UNSET_INTEGER` sentinel values that IBKR emits for unavailable fields.
fn is_ibkr_unset_sentinel(s: &str) -> bool {
    let bytes = s.as_bytes();
    bytes.len() >= 12 && &bytes[..8] == b"1.797693" && bytes.iter().any(|&b| b == b'e' || b == b'E')
}

/// Returns `true` when an inbound IBKR TWS v228 frame is strictly transient market data
/// (`MarketDepth`, `TickPrice`, `TickSize`, `TickString`, `TickGeneric`, `TickSnapshotEnd`)
/// eligible for rolling retention, keeping account summaries, positions, executions, commissions,
/// contract declarations, open/completed orders, clocks, errors, and all outbound requests
/// strictly permanent.
pub fn is_rolling_v228_frame(payload: &[u8]) -> bool {
    if payload.len() < 4 {
        return false;
    }
    let wire_id = u32::from_be_bytes([payload[0], payload[1], payload[2], payload[3]]);
    matches!(
        wire_id,
        MSG_TICK_PRICE
            | MSG_TICK_SIZE
            | MSG_MARKET_DEPTH
            | MSG_MARKET_DEPTH_L2
            | MSG_TICK_GENERIC
            | MSG_TICK_STRING
            | MSG_TICK_SNAPSHOT_END
    )
}

#[derive(Clone)]
struct DepthSubState {
    listing_code: String,
    bids_by_pos: Vec<BookLevel>,
    asks_by_pos: Vec<BookLevel>,
    emitted_snapshot: bool,
}

/// Emit the exact change in the reconstructed price ladder, retaining the dependency on every
/// earlier positional callback. A reconstructed ladder is not a new independent source snapshot.
fn depth_price_changes(
    before: &[BookLevel],
    after: &[BookLevel],
    side: Side,
) -> Vec<view::LevelUpdate> {
    let mut changes = Vec::new();
    for old in before {
        if !after.iter().any(|new| new.price == old.price) {
            changes.push(view::LevelUpdate {
                side,
                price: old.price.clone(),
                qty: Q::zero(),
                op: view::LevelOp::SetLevel,
            });
        }
    }
    for new in after {
        if !before
            .iter()
            .any(|old| old.price == new.price && old.qty == new.qty)
        {
            changes.push(view::LevelUpdate {
                side,
                price: new.price.clone(),
                qty: new.qty.clone(),
                op: view::LevelOp::SetLevel,
            });
        }
    }
    changes
}

fn depth_price_levels(positions: &[BookLevel]) -> Vec<BookLevel> {
    let mut levels: Vec<BookLevel> = Vec::new();
    for level in positions {
        if let Some(existing) = levels
            .iter_mut()
            .find(|existing| existing.price == level.price)
        {
            existing.qty = existing.qty.add(&level.qty);
        } else {
            levels.push(level.clone());
        }
    }
    levels
}

#[derive(Clone)]
struct TopSubState {
    reportable_requested: bool,
    listing_code: String,
    live: bool,
    bid_px: Option<Q>,
    bid_sz: Option<Q>,
    ask_px: Option<Q>,
    ask_sz: Option<Q>,
}

/// Pure wire-protocol session decoder for TWS v228 request-scoped streams (`req_id -> listing`
/// and positional `MarketDepth` / `TickPrice` / `TickSize` / `RTVolume` reconstruction).
///
/// Emits raw contract-scoped `BookSnapshot` / `TradePrint` events with ZERO domain mirror logic:
/// shared-liquidity deduplication across complementary listings happens exclusively in `view::View`
/// when licensed by a provenance-cited `SharedBookMirrorRule`.
#[derive(Default)]
pub struct IbkrSessionFold {
    pub(crate) reportable: Option<crate::delivery::ReportablePrint>,
    pub(crate) retired_subscription: Option<(Agreement, BookExtent)>,
    pub(crate) reports:reports::Session,
    depth_subs: BTreeMap<(u64, i32), DepthSubState>,
    top_subs: BTreeMap<(u64, i32), TopSubState>,
    managed_accounts: BTreeMap<u64, String>,
    order_accounts: BTreeMap<(u64, i32), String>,
    exec_accounts: BTreeMap<(u64, String), String>,
}

impl TopSubState {
    fn clear(&mut self) {
        self.live = false;
        self.bid_px = None;
        self.bid_sz = None;
        self.ask_px = None;
        self.ask_sz = None;
    }

    fn snapshot(&self, stream_id: u64) -> Event {
        let side = |p: &Option<Q>, s: &Option<Q>| match (p, s) {
            (Some(price), Some(qty)) if self.live && qty.is_positive() => vec![BookLevel {
                price: price.clone(),
                qty: qty.clone(),
            }],
            _ => Vec::new(),
        };
        Event::BookSnapshot {
            origin: ORIGIN.into(),
            stream_id,
            listing: listing_agreement(&self.listing_code),
            extent: BookExtent::Top,
            bids: side(&self.bid_px, &self.bid_sz),
            asks: side(&self.ask_px, &self.ask_sz),
            sequence: None,
        }
    }
}

impl IbkrSessionFold {
    pub(crate) fn close_stream(&mut self, stream: u64) {
        self.depth_subs.retain(|(id, _), _| *id != stream);
        self.top_subs.retain(|(id, _), _| *id != stream);
        self.managed_accounts.remove(&stream);
        self.reports.close(stream);
        self.order_accounts.retain(|(id, _), _| *id != stream);
        self.exec_accounts.retain(|(id, _), _| *id != stream);
    }

    pub fn new() -> Self {
        Self::default()
    }

    fn retire_top(&mut self, stream_id: u64, req_id: i32) -> Option<(Agreement, BookExtent)> {
        self.top_subs
            .remove(&(stream_id, req_id))
            .map(|sub| (listing_agreement(&sub.listing_code), BookExtent::Top))
    }

    /// Observe an outbound (`Direction::Out`) TWS v228 request frame to bind `(stream_id, req_id)`
    /// to its exact `ContractSpec`.
    pub fn on_outbound(
        &mut self,
        stream_id: u64,
        payload: &[u8],
    ) -> Option<(Agreement, BookExtent)> {
        let Ok(req) = decode_sent_v228(payload) else {
            self.reports.interrupt(stream_id);
            return None;
        };
        self.reports.request(stream_id,&req,payload);
        match req {
            Request::ReqMktDepth {
                req_id, contract, ..
            } => {
                if let Some(listing_code) = contract.listing_code() {
                    self.depth_subs.insert(
                        (stream_id, req_id),
                        DepthSubState {
                            listing_code,
                            bids_by_pos: Vec::new(),
                            asks_by_pos: Vec::new(),
                            emitted_snapshot: false,
                        },
                    );
                }
            }
            Request::CancelMktDepth { req_id, .. } => {
                return self
                    .depth_subs
                    .remove(&(stream_id, req_id))
                    .map(|s| (listing_agreement(&s.listing_code), BookExtent::Full));
            }
            Request::ReqMktData {
                req_id, contract, generic_tick_list, snapshot,
            } => {
                if let Some(listing_code) = contract.listing_code() {
                    self.top_subs.insert(
                        (stream_id, req_id),
                        TopSubState {
                            reportable_requested: !snapshot && generic_tick_list.split(',').any(|code|code=="375"),
                            listing_code,
                            live: false,
                            bid_px: None,
                            bid_sz: None,
                            ask_px: None,
                            ask_sz: None,
                        },
                    );
                }
            }
            Request::CancelMktData { req_id } => return self.retire_top(stream_id, req_id),
            Request::StartApi { .. }
            | Request::ReqMarketDataType { .. }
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
            | Request::ReqCompletedOrders { .. }
            | Request::PlaceOrder { .. }
            | Request::CancelOrder { .. } => {}
        }
        None
    }

    /// Decode an inbound (`Direction::In`) TWS v228 frame using the session's active `req_id`
    /// bindings for `MarketDepth`, `TickPrice`, `TickSize`, and `TickString` (`RTVolume`), and
    /// delegating all stateless frames to [`decode`].
    pub fn decode_inbound(
        &mut self,
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Result<Vec<Event>, DecodeError> {
        self.reportable = None;
        self.retired_subscription = None;
        let msg = decode_v228(payload).inspect_err(|_|self.reports.interrupt(stream_id))?;
        // These ticker replies cannot interrupt an in-flight account report.
        // 10090 preserves subscription-independent ticks. 300 can follow
        // cancellation of a request already terminated by 354.
        if let TwsMessage::ErrorMessage {
            id,
            error_code: Some(code @ (300 | 354 | 10090)),
            ..
        } = &msg
        {
            if *code == 354 {
                self.retired_subscription = id.and_then(|req| self.retire_top(stream_id, req));
            }
            return Ok(Vec::new());
        }
        self.reports.receive(stream_id,&msg,payload);
        match msg {
            TwsMessage::MarketDepth {
                req_id,
                position: Some(pos),
                operation: Some(op),
                side: Some(tws_side),
                price,
                size,
                ..
            } => {
                let Some(sub) = self.depth_subs.get_mut(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                let invalid = |reason| DecodeError::new(ORIGIN, channel, reason);
                let before_bids = depth_price_levels(&sub.bids_by_pos);
                let before_asks = depth_price_levels(&sub.asks_by_pos);
                let ladder = match tws_side {
                    1 => &mut sub.bids_by_pos,
                    0 => &mut sub.asks_by_pos,
                    _ => return Err(invalid("invalid depth side")),
                };
                // Positions index the ladder *before* this operation. Never cap it at
                // requested rows: an insertion can precede the displaced row's delete.
                let pos = usize::try_from(pos).map_err(|_| invalid("negative depth position"))?;
                if pos > ladder.len() || (op != 0 && pos == ladder.len()) {
                    return Err(invalid("depth operation outside current ladder"));
                }
                match op {
                    0 | 1 => {
                        let px = price
                            .as_deref()
                            .ok_or_else(|| invalid("missing depth price"))?;
                        let sz = size
                            .as_deref()
                            .ok_or_else(|| invalid("missing depth quantity"))?;
                        let price = parse_q_str(ORIGIN, channel, "MarketDepth.price", px)?;
                        let qty = parse_q_str(ORIGIN, channel, "MarketDepth.size", sz)?;
                        if !qty.is_positive() {
                            return Err(invalid("nonpositive depth quantity"));
                        }
                        let row = BookLevel { price, qty };
                        if op == 0 {
                            ladder.insert(pos, row);
                        } else {
                            ladder[pos] = row;
                        }
                    }
                    2 => {
                        ladder.remove(pos);
                    }
                    _ => return Err(invalid("invalid depth operation")),
                }
                let bids = depth_price_levels(&sub.bids_by_pos);
                let asks = depth_price_levels(&sub.asks_by_pos);
                if sub.emitted_snapshot {
                    let mut updates = depth_price_changes(&before_bids, &bids, Side::Buy);
                    updates.extend(depth_price_changes(&before_asks, &asks, Side::Sell));
                    return Ok(vec![Event::BookUpdates {
                        origin: ORIGIN.to_owned(),
                        stream_id,
                        listing: listing_agreement(&sub.listing_code),
                        updates,
                        sequence: None,
                    }]);
                }
                sub.emitted_snapshot = true;
                Ok(vec![Event::BookSnapshot {
                    origin: ORIGIN.to_owned(),
                    stream_id,
                    listing: listing_agreement(&sub.listing_code),
                    extent: BookExtent::Full,
                    bids,
                    asks,
                    sequence: None,
                }])
            }
            TwsMessage::MarketDepth { .. } => Err(DecodeError::new(
                ORIGIN,
                channel,
                "incomplete depth address",
            )),
            TwsMessage::MarketDataType {
                req_id,
                market_data_type,
            } => {
                let Some(sub) = self.top_subs.get_mut(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                let live = market_data_type == MarketDataType::Live;
                if sub.live == live {
                    return Ok(Vec::new());
                }
                sub.clear();
                sub.live = live;
                Ok(vec![sub.snapshot(stream_id)])
            }
            TwsMessage::TickPrice {
                req_id,
                tick_type: 66 | 67,
                ..
            }
            | TwsMessage::TickSize {
                req_id,
                tick_type: 69 | 70,
                ..
            } => {
                let Some(sub) = self.top_subs.get_mut(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                sub.clear();
                Ok(vec![sub.snapshot(stream_id)])
            }
            TwsMessage::TickPrice {
                req_id,
                tick_type: side @ (1 | 2),
                price,
                size,
            } => {
                let Some(sub) = self.top_subs.get_mut(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                if !sub.live {
                    return Ok(Vec::new());
                }
                // TickPrice contains the size for this price (field 4). Never borrow
                // the previous price's size, even for the duration of one callback.
                let parse = |raw: Option<String>, field| {
                    raw.filter(|s| !s.is_empty() && !is_ibkr_unset_sentinel(s))
                        .map(|s| parse_q_str(ORIGIN, channel, field, &s))
                        .transpose()
                };
                let px = parse(price, "TickPrice.price")?;
                let qty = parse(size, "TickPrice.size")?;
                let px =
                    px.filter(|p| *p != Q::one().neg() || qty.as_ref().is_some_and(Q::is_positive));
                if side == 1 {
                    sub.bid_px = px;
                    sub.bid_sz = qty;
                } else {
                    sub.ask_px = px;
                    sub.ask_sz = qty;
                }
                Ok(vec![sub.snapshot(stream_id)])
            }
            TwsMessage::TickSize {
                req_id,
                tick_type: side @ (0 | 3),
                size,
            } => {
                let Some(sub) = self.top_subs.get_mut(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                if !sub.live {
                    return Ok(Vec::new());
                }
                let qty = size
                    .filter(|s| !s.is_empty() && !is_ibkr_unset_sentinel(s))
                    .map(|s| parse_q_str(ORIGIN, channel, "TickSize.size", &s))
                    .transpose()?;
                if side == 0 {
                    sub.bid_sz = qty;
                } else {
                    sub.ask_sz = qty;
                }
                Ok(vec![sub.snapshot(stream_id)])
            }
            TwsMessage::TickString {
                req_id,
                tick_type: kind @ (48 | 77),
                value: Some(rt),
            } => {
                let Some(sub) = self.top_subs.get(&(stream_id, req_id)) else {
                    return Ok(Vec::new());
                };
                if !sub.live {
                    return Ok(Vec::new());
                }
                let mut parts = rt.split(';');
                let (Some(px_s), Some(sz_s)) = (parts.next(), parts.next()) else {
                    return Ok(Vec::new());
                };
                let mut ts_s = "";
                if let Some(t) = parts.next() {
                    ts_s = t;
                }
                if px_s.is_empty() || sz_s.is_empty() {
                    return Ok(Vec::new());
                }
                let price = parse_q_str(ORIGIN, channel, "RTVolume.price", px_s)?;
                let qty = parse_q_str(ORIGIN, channel, "RTVolume.size", sz_s)?;
                if !price.is_positive() || !qty.is_positive() {
                    return Ok(Vec::new());
                }
                // 233/48 includes unreportable sales. Only a live request
                // for 375 followed by a single 77 sale supplies the separate
                // corroboration coordinate; neither implies an aggressor.
                if kind == 77 && sub.reportable_requested
                    && matches!((parts.next(), parts.next(), parts.next(), parts.next()),
                        (Some(_), Some(_), Some("true"), None))
                {
                    if let Ok(ms) = ts_s.parse::<u64>() {
                        if let Some(event_wall_ns) = ms.checked_mul(1_000_000).filter(|t| *t>0) {
                            self.reportable=Some(crate::delivery::ReportablePrint {
                                stream:stream_id, request:req_id, event_wall_ns, resolution_ns:1_000_000,
                            });
                        }
                    }
                }
                let event_ts = match ts_s.parse::<i64>() {
                    Ok(ms) if ms > 0 => Some(crate::num::unix_millis_instant(ORIGIN, ms)),
                    _ => None,
                };
                Ok(vec![Event::TradePrint {
                    origin: ORIGIN.to_owned(),
                    listing: listing_agreement(&sub.listing_code),
                    side: None,
                    price,
                    qty,
                    trade_id: format!("ibkr:{req_id}:{ts_s}"),
                    event_ts,
                    sending_ts: None,
                }])
            }
            TwsMessage::ManagedAccounts { accounts } => {
                self.managed_accounts.remove(&stream_id);
                if let [only] = accounts.as_slice() {
                    if !only.is_empty() { self.managed_accounts.insert(stream_id, only.clone()); }
                }
                decode_tws(channel, account, payload)
            }
            TwsMessage::OpenOrder(ref oo) => {
                let mut eff = account;
                if let Some(ref a) = oo.order.account {
                    if !a.is_empty() {
                        if let Some(oid) = oo.order_id.or(oo.order.order_id) {
                            self.order_accounts.insert((stream_id, oid), a.clone());
                        }
                        eff = a.as_str();
                    }
                }
                if eff.is_empty() {
                    if let Some(m) = self.managed_accounts.get(&stream_id) {
                        eff = m.as_str();
                    }
                }
                decode_tws(channel, eff, payload)
            }
            TwsMessage::OrderStatus { order_id, .. } => {
                let mut eff = account;
                if eff.is_empty() {
                    if let Some(oid) = order_id {
                        if let Some(a) = self.order_accounts.get(&(stream_id, oid)) {
                            eff = a.as_str();
                        }
                    }
                }
                if eff.is_empty() {
                    if let Some(m) = self.managed_accounts.get(&stream_id) {
                        eff = m.as_str();
                    }
                }
                decode_tws(channel, eff, payload)
            }
            TwsMessage::ExecutionDetails(ref exec) => {
                let mut eff = account;
                if let Some(ref a) = exec.account {
                    if !a.is_empty() {
                        if let Some(ref eid) = exec.exec_id {
                            self.exec_accounts
                                .insert((stream_id, eid.clone()), a.clone());
                        }
                        eff = a.as_str();
                    }
                }
                if eff.is_empty() {
                    if let Some(m) = self.managed_accounts.get(&stream_id) {
                        eff = m.as_str();
                    }
                }
                decode_tws(channel, eff, payload)
            }
            TwsMessage::CommissionReport { ref exec_id, .. } => {
                let mut eff = account;
                if eff.is_empty() {
                    if let Some(eid) = exec_id {
                        if let Some(a) = self.exec_accounts.get(&(stream_id, eid.clone())) {
                            eff = a.as_str();
                        }
                    }
                }
                if eff.is_empty() {
                    if let Some(m) = self.managed_accounts.get(&stream_id) {
                        eff = m.as_str();
                    }
                }
                decode_tws(channel, eff, payload)
            }
            TwsMessage::ErrorMessage { id, error_code, .. } => {
                // Handle documented IBKR TWS intra-run market-data & connectivity invalidations
                // (`https://www.interactivebrokers.com/docs/tws-api/doc/error/codes`):
                // - 317: Market depth data has been RESET for `req_id` -> clear session depth book
                //   and emit an empty full BookSnapshot for that listing.
                // - 1100 / 2110: Backend connectivity lost while local TWS socket stays alive ->
                //   clear all session books and emit `Event::Maintenance { active: true }`.
                // - 1101: Connectivity restored, market/account data LOST -> clear session caches
                //   and emit `Event::Maintenance { active: false }`.
                // - 1102: Connectivity restored, data maintained -> clear maintenance flag.
                match error_code {
                    Some(317) => {
                        if let Some(req_id) = id {
                            if let Some(sub) = self.depth_subs.get_mut(&(stream_id, req_id)) {
                                sub.bids_by_pos.clear();
                                sub.asks_by_pos.clear();
                                sub.emitted_snapshot = true;
                                return Ok(vec![Event::BookSnapshot {
                                    origin: ORIGIN.to_owned(),
                                    listing: listing_agreement(&sub.listing_code),
                                    extent: BookExtent::Full,
                                    bids: Vec::new(),
                                    asks: Vec::new(),
                                    stream_id,
                                    sequence: None,
                                }]);
                            }
                        }
                        Ok(Vec::new())
                    }
                    Some(code @ (1100 | 2110 | 1101)) => {
                        for ((sid, _), sub) in &mut self.depth_subs {
                            if *sid == stream_id {
                                sub.bids_by_pos.clear();
                                sub.asks_by_pos.clear();
                                sub.emitted_snapshot = false;
                            }
                        }
                        for ((sid, _), top) in &mut self.top_subs {
                            if *sid == stream_id {
                                top.clear();
                            }
                        }
                        Ok(vec![Event::Maintenance {
                            origin: ORIGIN.to_owned(),
                            active: code != 1101,
                        }])
                    }
                    Some(1102) => Ok(vec![Event::Maintenance {
                        origin: ORIGIN.to_owned(),
                        active: false,
                    }]),
                    _ => {
                        let eff = if account.is_empty() {
                            match self.managed_accounts.get(&stream_id) {
                                Some(m) => m.as_str(),
                                None => account,
                            }
                        } else {
                            account
                        };
                        decode_tws(channel, eff, payload)
                    }
                }
            }
            TwsMessage::NextValidId { .. }
            | TwsMessage::TickPrice { .. }
            | TwsMessage::TickSize { .. }
            | TwsMessage::TickString { .. }
            | TwsMessage::TickGeneric { .. }
            | TwsMessage::TickSnapshotEnd { .. }
            | TwsMessage::AccountValue { .. }
            | TwsMessage::PortfolioValue { .. }
            | TwsMessage::AccountUpdateTime { .. }
            | TwsMessage::AccountDataEnd { .. }
            | TwsMessage::ContractData { .. }
            | TwsMessage::ContractDataEnd { .. }
            | TwsMessage::ExecutionDetailsEnd { .. }
            | TwsMessage::Position { .. }
            | TwsMessage::PositionEnd
            | TwsMessage::OpenOrdersEnd
            | TwsMessage::CompletedOrdersEnd
            | TwsMessage::AccountSummary { .. }
            | TwsMessage::AccountSummaryEnd { .. }
            | TwsMessage::SecDefOptParameter { .. }
            | TwsMessage::SecDefOptParameterEnd { .. }
            | TwsMessage::CurrentTime { .. }
            | TwsMessage::CurrentTimeInMillis { .. }
            | TwsMessage::ConfigResponse { .. }
            | TwsMessage::OtherDocumented { .. } => {
                let eff = if account.is_empty() {
                    match self.managed_accounts.get(&stream_id) {
                        Some(m) => m.as_str(),
                        None => account,
                    }
                } else {
                    account
                };
                decode_tws(channel, eff, payload)
            }
        }
    }
}

// --- Zero-unsafe protobuf wire encoder / decoder ------------------------------------------------

enum ProtoVal<'a> {
    Varint(u64),
    Bytes(&'a [u8]),
    Fixed64(u64),
    Fixed32,
}

fn proto_utf8(channel: &str, bytes: &[u8]) -> Result<String, DecodeError> {
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|err| {
            DecodeError::new(
                ORIGIN,
                channel,
                format!("invalid UTF-8 in TWS field: {err}"),
            )
        })
}

fn pb_as_i32(val: ProtoVal<'_>, field: &str) -> Result<i32, DecodeError> {
    match val {
        ProtoVal::Varint(v) => {
            let signed = i64::from_le_bytes(v.to_le_bytes());
            i32::try_from(signed).map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    "tws",
                    format!("int32 overflow in {field}: {signed}"),
                )
            })
        }
        ProtoVal::Bytes(_) | ProtoVal::Fixed64(_) | ProtoVal::Fixed32 => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected varint in {field}"),
        )),
    }
}

fn pb_as_i64(val: ProtoVal<'_>, field: &str) -> Result<i64, DecodeError> {
    match val {
        ProtoVal::Varint(v) => Ok(i64::from_le_bytes(v.to_le_bytes())),
        ProtoVal::Bytes(_) | ProtoVal::Fixed64(_) | ProtoVal::Fixed32 => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected varint in {field}"),
        )),
    }
}

fn pb_as_bool(val: ProtoVal<'_>, field: &str) -> Result<bool, DecodeError> {
    match val {
        ProtoVal::Varint(0) => Ok(false),
        ProtoVal::Varint(1) => Ok(true),
        ProtoVal::Varint(v) => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("invalid bool varint {v} in {field}"),
        )),
        ProtoVal::Bytes(_) | ProtoVal::Fixed64(_) | ProtoVal::Fixed32 => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected bool varint in {field}"),
        )),
    }
}

fn pb_as_f64(val: ProtoVal<'_>, field: &str) -> Result<f64, DecodeError> {
    match val {
        ProtoVal::Fixed64(bits) => Ok(f64::from_bits(bits)),
        ProtoVal::Varint(_) | ProtoVal::Bytes(_) | ProtoVal::Fixed32 => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected fixed64 in {field}"),
        )),
    }
}

fn pb_as_bytes<'a>(val: ProtoVal<'a>, field: &str) -> Result<&'a [u8], DecodeError> {
    match val {
        ProtoVal::Bytes(b) => Ok(b),
        ProtoVal::Varint(_) | ProtoVal::Fixed64(_) | ProtoVal::Fixed32 => Err(DecodeError::new(
            ORIGIN,
            "tws",
            format!("expected bytes in {field}"),
        )),
    }
}

fn pb_as_str<'a>(val: ProtoVal<'a>, field: &str) -> Result<&'a str, DecodeError> {
    let b = pb_as_bytes(val, field)?;
    std::str::from_utf8(b)
        .map_err(|err| DecodeError::new(ORIGIN, "tws", format!("invalid UTF-8 in {field}: {err}")))
}

fn split_nul_fields(payload: &[u8]) -> Result<Vec<&str>, DecodeError> {
    if payload.last() != Some(&0) {
        return Err(DecodeError::new(
            ORIGIN,
            "tws",
            "TWS text frame missing trailing NUL",
        ));
    }
    let body = &payload[..payload.len() - 1];
    let mut fields = Vec::new();
    for seg in body.split(|&b| b == 0) {
        let s = std::str::from_utf8(seg).map_err(|err| {
            DecodeError::new(ORIGIN, "tws", format!("invalid UTF-8 in text field: {err}"))
        })?;
        fields.push(s);
    }
    Ok(fields)
}

fn parse_proto_fields(mut data: &[u8]) -> Result<Vec<(u32, ProtoVal<'_>)>, DecodeError> {
    let mut out = Vec::new();
    while !data.is_empty() {
        let (tag, rest) = read_varint(data)?;
        data = rest;
        let field_num = u32::try_from(tag >> 3)
            .map_err(|_| DecodeError::new(ORIGIN, "tws", "protobuf field number overflow"))?;
        let wire_type = tag & 0x07;
        match wire_type {
            0 => {
                let (v, rest) = read_varint(data)?;
                data = rest;
                out.push((field_num, ProtoVal::Varint(v)));
            }
            1 => {
                if data.len() < 8 {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated fixed64"));
                }
                let bits = u64::from_le_bytes([
                    data[0], data[1], data[2], data[3], data[4], data[5], data[6], data[7],
                ]);
                data = &data[8..];
                out.push((field_num, ProtoVal::Fixed64(bits)));
            }
            2 => {
                let (len, rest) = read_varint(data)?;
                let len = usize::try_from(len)
                    .map_err(|_| DecodeError::new(ORIGIN, "tws", "bytes length overflow"))?;
                if rest.len() < len {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated protobuf bytes"));
                }
                let (slice, tail) = rest.split_at(len);
                data = tail;
                out.push((field_num, ProtoVal::Bytes(slice)));
            }
            5 => {
                if data.len() < 4 {
                    return Err(DecodeError::new(ORIGIN, "tws", "truncated fixed32"));
                }
                data = &data[4..];
                out.push((field_num, ProtoVal::Fixed32));
            }
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    "tws",
                    format!("unsupported protobuf wire type {other}"),
                ))
            }
        }
    }
    Ok(out)
}

fn read_varint(data: &[u8]) -> Result<(u64, &[u8]), DecodeError> {
    let mut val: u64 = 0;
    let mut shift: u32 = 0;
    for (idx, &b) in data.iter().enumerate() {
        if shift >= 64 {
            return Err(DecodeError::new(ORIGIN, "tws", "varint overflow"));
        }
        if shift == 63 && (b & 0xFE) != 0 {
            return Err(DecodeError::new(ORIGIN, "tws", "10th varint byte overflow"));
        }
        val |= u64::from(b & 0x7F) << shift;
        if (b & 0x80) == 0 {
            return Ok((val, &data[idx + 1..]));
        }
        shift += 7;
    }
    Err(DecodeError::new(ORIGIN, "tws", "truncated varint"))
}

fn pb_put_varint(out: &mut Vec<u8>, mut val: u64) {
    loop {
        let low = u8::try_from(val & 0x7F).expect("7 bits fit u8");
        val >>= 7;
        if val == 0 {
            out.push(low);
            break;
        }
        out.push(low | 0x80);
    }
}

fn pb_put_tag(out: &mut Vec<u8>, field_num: u32, wire_type: u8) {
    let tag = (u64::from(field_num) << 3) | u64::from(wire_type);
    pb_put_varint(out, tag);
}

fn pb_put_int32(out: &mut Vec<u8>, field_num: u32, value: i32) {
    pb_put_tag(out, field_num, 0);
    let raw = u64::from_le_bytes(i64::from(value).to_le_bytes());
    pb_put_varint(out, raw);
}

fn pb_put_bool(out: &mut Vec<u8>, field_num: u32, value: bool) {
    pb_put_tag(out, field_num, 0);
    pb_put_varint(out, u64::from(value));
}

fn pb_put_double(out: &mut Vec<u8>, field_num: u32, value: f64) {
    pb_put_tag(out, field_num, 1);
    out.extend_from_slice(&value.to_le_bytes());
}

fn pb_put_bytes(out: &mut Vec<u8>, field_num: u32, bytes: &[u8]) {
    pb_put_tag(out, field_num, 2);
    pb_put_varint(out, u64::try_from(bytes.len()).expect("len fits u64"));
    out.extend_from_slice(bytes);
}

fn pb_put_str(out: &mut Vec<u8>, field_num: u32, text: &str) {
    pb_put_bytes(out, field_num, text.as_bytes());
}

fn xml_unescape_attr(raw: &str) -> String {
    raw.replace("&amp;", "&")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
}

/// Extract attributes from one XML start/self-closing tag body (everything between `<TagName` and `>`).
fn parse_xml_attrs(body: &str) -> BTreeMap<String, String> {
    let mut attrs = BTreeMap::new();
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && (bytes[i].is_ascii_whitespace() || bytes[i] == b'/') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let name_start = i;
        while i < bytes.len()
            && !bytes[i].is_ascii_whitespace()
            && bytes[i] != b'='
            && bytes[i] != b'/'
        {
            i += 1;
        }
        let name = &body[name_start..i];
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || bytes[i] != b'=' {
            continue;
        }
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() || (bytes[i] != b'"' && bytes[i] != b'\'') {
            continue;
        }
        let quote = bytes[i];
        i += 1;
        let val_start = i;
        while i < bytes.len() && bytes[i] != quote {
            i += 1;
        }
        if !name.is_empty() && i <= bytes.len() {
            attrs.insert(name.to_owned(), xml_unescape_attr(&body[val_start..i]));
        }
        if i < bytes.len() {
            i += 1;
        }
    }
    attrs
}

/// Parse an IBKR Flex `dateTime` (`YYYYMMDD;HHMMSS[ TZ]` or `YYYYMMDD`) into a `UtcInstant`.
///
/// Activity Flex timestamps default to IBKR server time (`America/New_York`) when no explicit
/// timezone suffix is configured; when a timezone suffix is present (`UTC`, `GMT`, `EST`, `EDT`,
/// `CST`, `CDT`, `MST`, `MDT`, `PST`, `PDT`, or any IANA `chrono_tz::Tz` name), it is parsed in
/// that declared zone. An ambiguous/skipped local time or an unrecognized zone returns `None`.
fn parse_flex_datetime(raw: &str) -> Option<UtcInstant> {
    use chrono::{FixedOffset, NaiveDateTime, TimeZone};
    let trimmed = raw.trim();
    if trimmed.len() < 8 {
        return None;
    }
    let y = trimmed.get(0..4)?;
    let mo = trimmed.get(4..6)?;
    let d = trimmed.get(6..8)?;
    if trimmed.as_bytes().get(8) != Some(&b';') {
        if trimmed.len() != 8 {
            return None;
        }
        let rfc = format!("{y}-{mo}-{d}T00:00:00Z");
        return parse_rfc3339("ibkr", &rfc);
    }
    if trimmed.len() < 15 {
        return None;
    }
    let h = trimmed.get(9..11)?;
    let mi = trimmed.get(11..13)?;
    let s = trimmed.get(13..15)?;
    let stamp_str = format!("{y}{mo}{d} {h}:{mi}:{s}");
    let Ok(local) = NaiveDateTime::parse_from_str(&stamp_str, "%Y%m%d %H:%M:%S") else {
        return None;
    };
    let tz_raw = match trimmed.get(15..) {
        Some(rest) => rest.trim(),
        None => "",
    };
    let secs = if tz_raw.is_empty() {
        chrono_tz::America::New_York
            .from_local_datetime(&local)
            .single()?
            .timestamp()
    } else {
        let fixed_hours = match tz_raw {
            "UTC" | "GMT" | "Z" => Some(0),
            "EST" => Some(-5),
            "EDT" => Some(-4),
            "CST" => Some(-6),
            "CDT" => Some(-5),
            "MST" => Some(-7),
            "MDT" => Some(-6),
            "PST" => Some(-8),
            "PDT" => Some(-7),
            _ => None,
        };
        match fixed_hours {
            Some(hours) => FixedOffset::east_opt(hours * 3600)?
                .from_local_datetime(&local)
                .single()?
                .timestamp(),
            None => {
                let Ok(zone) = tz_raw.parse::<chrono_tz::Tz>() else {
                    return None;
                };
                zone.from_local_datetime(&local).single()?.timestamp()
            }
        }
    };
    Some(unix_secs_instant(ORIGIN, secs))
}

/// Parse an IBKR Flex calendar date (`YYYYMMDD` or `YYYY-MM-DD`) into `(year, month, day)`.
fn parse_flex_yyyymmdd(raw: &str) -> Option<(u32, u8, u8)> {
    let trimmed = raw.trim();
    let (y_s, m_s, d_s) = if trimmed.len() == 8 && trimmed.bytes().all(|b| b.is_ascii_digit()) {
        (&trimmed[0..4], &trimmed[4..6], &trimmed[6..8])
    } else if trimmed.len() == 10 && trimmed.as_bytes()[4] == b'-' && trimmed.as_bytes()[7] == b'-'
    {
        (&trimmed[0..4], &trimmed[5..7], &trimmed[8..10])
    } else {
        return None;
    };
    let y: u32 = match y_s.parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let m: u8 = match m_s.parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    let d: u8 = match d_s.parse() {
        Ok(v) => v,
        Err(_) => return None,
    };
    if y < 1900 || !(1..=12).contains(&m) || !(1..=31).contains(&d) {
        return None;
    }
    Some((y, m, d))
}

/// A figure a Flex statement states as of its period's close, as that statement's term.
///
/// A Flex statement is a periodic report: its ending cash and open positions are the account as
/// it stood when the period closed, and the statement arrives whenever it is next fetched. They
/// are not the account's balance or inventory now, which the TWS session states; read as those,
/// the closing cash of a period before a fill is a later total no posting explains, and the
/// account stays pending on every tape begun after it (tape-20261214T0615Z: TWS 58.43, then the
/// statement through 11 December stating 59.00). What the statement gives the account's
/// history is its postings.
fn flex_period_term(account: &str, name: &str, value: Q) -> Event {
    Event::AccountTerms {
        replace_scope: false,
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        scope: Agreement::of(Scoped::of(b"statement_period", account.as_bytes())),
        params: vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", name.as_bytes())),
            value: ParamValue::Scalar { value },
        }],
    }
}

/// Zero-dependency structural XML decoder for IBKR Flex Web Service Activity Statements
/// (`channel == "flex/statement"`). Emits exact `CashPosting`s and `Fill`s, and the period's
/// closing cash and positions as the statement's terms ([`flex_period_term`]), each a fact the
/// statement itself states.
fn decode_flex_statement(
    channel: &str,
    default_account: &str,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let text = std::str::from_utf8(payload)
        .map_err(|_| DecodeError::new(ORIGIN, channel, "flex statement is not valid UTF-8"))?;
    let trimmed = text.trim();
    if trimmed.as_bytes().first() != Some(&b'<') {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "flex statement does not begin with XML tag",
        ));
    }

    let mut events: Vec<Event> = Vec::new();
    let mut saw_statement = false;
    let mut cur_account = default_account.to_owned();
    let mut account_information = false;
    let mut through = None;
    let mut cur_base_currency: Option<String> = None;
    let mut cur_saw_currency_cash_report = false;
    let mut cur_base_summary_cash: Option<(String, Q)> = None;
    let mut cur_currencies: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut cur_saw_open_positions = false;
    let mut cur_open_position_count: usize = 0;
    let mut row_seq: u64 = 0;

    #[allow(clippy::too_many_arguments)]
    let flush_statement = |events: &mut Vec<Event>,
                           account: &str,
                           base_currency: Option<&str>,
                           saw_currency_cash_report: bool,
                           base_summary_cash: Option<(String, Q)>,
                           currencies: &mut std::collections::BTreeSet<String>,
                           saw_open_positions: bool,
                           open_position_count: usize| {
        // Single-currency IBKR accounts omit per-currency `CashReportCurrency` rows and emit only
        // `levelOfDetail="BaseCurrency"` / `currency="BASE_SUMMARY"`. Bind `BASE_SUMMARY` to the
        // declared base currency strictly when NO other currency appears anywhere in the statement
        // (zero FX coercion on multi-currency accounts).
        if !saw_currency_cash_report {
            if let (Some((summary_acct, ending)), Some(base_ccy)) =
                (base_summary_cash, base_currency)
            {
                if currencies.iter().all(|c| c == base_ccy) {
                    currencies.insert(base_ccy.to_owned());
                    events.push(flex_period_term(
                        &summary_acct,
                        &format!("ending cash {base_ccy}"),
                        ending,
                    ));
                }
            }
        }
        if saw_open_positions && open_position_count == 0 {
            events.push(flex_period_term(account, "ending positions", Q::zero()));
        }
    };

    let bytes = trimmed.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let Some(rel_lt) = bytes[i..].iter().position(|&b| b == b'<') else {
            break;
        };
        i += rel_lt + 1;
        if i >= bytes.len() {
            break;
        }
        // Skip comments, XML declarations, closing tags.
        if bytes[i] == b'!' || bytes[i] == b'?' || bytes[i] == b'/' {
            if let Some(rel_gt) = bytes[i..].iter().position(|&b| b == b'>') {
                i += rel_gt + 1;
                continue;
            }
            break;
        }
        // Find end of tag (respecting quoted attribute values).
        let tag_start = i;
        let mut in_quote: Option<u8> = None;
        while i < bytes.len() {
            let b = bytes[i];
            match in_quote {
                Some(q) if b == q => in_quote = None,
                Some(_) => {}
                None if b == b'"' || b == b'\'' => in_quote = Some(b),
                None if b == b'>' => break,
                None => {}
            }
            i += 1;
        }
        if i >= bytes.len() {
            return Err(DecodeError::new(ORIGIN, channel, "unterminated XML tag"));
        }
        let tag_slice = &trimmed[tag_start..i];
        i += 1;

        let name_end = match tag_slice
            .as_bytes()
            .iter()
            .position(|&b| b.is_ascii_whitespace() || b == b'/')
        {
            Some(pos) => pos,
            None => tag_slice.len(),
        };
        let tag_name = &tag_slice[..name_end];
        let attr_body = &tag_slice[name_end..];

        match tag_name {
            "Status" => {
                // Structural check of `<Status>Fail</Status>` / `<Status>Warn</Status>` body.
                if let Some(rel_end) = bytes[i..].iter().position(|&b| b == b'<') {
                    let status_val = trimmed[i..i + rel_end].trim();
                    if status_val == "Fail" || status_val == "Warn" {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("IBKR Flex statement response reported {status_val} status"),
                        ));
                    }
                }
            }
            "FlexStatement" => {
                if saw_statement {
                    flush_statement(
                        &mut events,
                        &cur_account,
                        cur_base_currency.as_deref(),
                        cur_saw_currency_cash_report,
                        cur_base_summary_cash.take(),
                        &mut cur_currencies,
                        cur_saw_open_positions,
                        cur_open_position_count,
                    );
                }
                saw_statement = true;
                let attrs = parse_xml_attrs(attr_body);
                if let Some(acct) = attrs.get("accountId").filter(|s| !s.is_empty()) {
                    cur_account = acct.clone();
                } else {
                    cur_account = default_account.to_owned();
                }
                account_information = false;
                through=attrs.get("toDate").and_then(|s|parse_flex_yyyymmdd(s));
                cur_base_currency = None;
                cur_saw_currency_cash_report = false;
                cur_base_summary_cash = None;
                cur_currencies.clear();
                cur_saw_open_positions = false;
                cur_open_position_count = 0;
            }
            "AccountInformation" => {
                let attrs = parse_xml_attrs(attr_body);
                if let Some(ccy) = attrs.get("currency").filter(|s| !s.is_empty()) {
                    cur_base_currency = Some(ccy.clone());
                    cur_currencies.insert(ccy.clone());
                }
                if !saw_statement || account_information || attrs.get("accountId").is_some_and(|a| a!=&cur_account) {
                    return Err(DecodeError::new(ORIGIN,channel,"ambiguous statement account information"));
                }
                account_information=true;
                if let Some(opened) = attrs.get("dateOpened").and_then(|s| parse_flex_yyyymmdd(s)) {
                    if let (Some(entity),Some(end))=(attrs.get("ibEntity").filter(|e|!e.is_empty()),through) {
                        if cur_account.is_empty() || opened>end {return Err(DecodeError::new(ORIGIN,channel,"invalid statement identity interval"));}
                        let day=|(y,m,d):(u32,u8,u8)|format!("{y:04}{m:02}{d:02}");
                        let field=|name:&[u8],text:&[u8]|Param{quantity:Quantity::of(Scoped::of(b"term",name)),value:ParamValue::Quantity{quantity:Quantity::of(Scoped::of(b"value",text))}};
                        events.push(Event::AccountTerms{
                            replace_scope: false,
                            origin:ORIGIN.to_owned(),account:cur_account.clone(),
                            scope:Agreement::of(Scoped::of(b"statement_identity",cur_account.as_bytes())),
                            params:vec![field(b"entity",entity.as_bytes()),field(b"opened",day(opened).as_bytes()),field(b"through",day(end).as_bytes()),field(b"statement",&view::source::sha256_digest(payload).lower_hex())],
                        });
                    }
                }
            }
            "OpenPositions" => {
                cur_saw_open_positions = true;
            }
            "CashReportCurrency" => {
                let attrs = parse_xml_attrs(attr_body);
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let level = match attrs.get("levelOfDetail") {
                    Some(l) => l.as_str(),
                    None => "",
                };
                let ccy_opt = attrs
                    .get("currency")
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let Some(ending_s) = attrs.get("endingCash").filter(|s| !s.is_empty()) else {
                    continue;
                };
                if ccy_opt.is_some_and(|c| c.eq_ignore_ascii_case("BASE_SUMMARY"))
                    || level.eq_ignore_ascii_case("BaseCurrency")
                {
                    let ending =
                        parse_q_str(ORIGIN, channel, "CashReportCurrency.endingCash", ending_s)?;
                    cur_base_summary_cash = Some((acct.to_owned(), ending));
                    continue;
                }
                if !level.is_empty() && !level.eq_ignore_ascii_case("Currency") {
                    continue;
                }
                let Some(ccy) = ccy_opt else {
                    continue;
                };
                let ending =
                    parse_q_str(ORIGIN, channel, "CashReportCurrency.endingCash", ending_s)?;
                cur_saw_currency_cash_report = true;
                cur_currencies.insert(ccy.to_owned());
                events.push(flex_period_term(acct, &format!("ending cash {ccy}"), ending));
            }
            "OpenPosition" => {
                cur_saw_open_positions = true;
                let attrs = parse_xml_attrs(attr_body);
                if attrs
                    .get("levelOfDetail")
                    .is_some_and(|l| !l.is_empty() && l.eq_ignore_ascii_case("LOT"))
                {
                    continue;
                }
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let code = attrs
                    .get("symbol")
                    .or_else(|| attrs.get("conid"))
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let pos_s = attrs.get("position").filter(|s| !s.is_empty());
                if let (Some(code), Some(pos_s)) = (code, pos_s) {
                    let qty = parse_q_str(ORIGIN, channel, "OpenPosition.position", pos_s)?;
                    if let Some(c) = attrs.get("currency").filter(|s| !s.is_empty()) {
                        cur_currencies.insert(c.clone());
                    }
                    events.push(flex_period_term(acct, &format!("ending position {code}"), qty));
                    cur_open_position_count += 1;
                }
            }
            "CashTransaction" => {
                row_seq += 1;
                let attrs = parse_xml_attrs(attr_body);
                if attrs
                    .get("levelOfDetail")
                    .is_some_and(|l| !l.is_empty() && l != "DETAIL")
                {
                    continue;
                }
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let ccy = attrs
                    .get("currency")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "CashTransaction missing currency")
                    })?;
                let amt_str = attrs
                    .get("amount")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "CashTransaction missing amount")
                    })?;
                let amount = parse_q_str(ORIGIN, channel, "amount", amt_str)?;
                let tx_id = attrs
                    .get("transactionID")
                    .or_else(|| attrs.get("actionID"))
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let dt_tag = match attrs.get("dateTime") {
                    Some(d) => d.as_str(),
                    None => "",
                };
                let posting_id = match tx_id {
                    Some(id) => format!("flex:cash:{id}"),
                    None => format!("flex:cash:{dt_tag}:{amt_str}:{row_seq}"),
                };
                let kind = match attrs.get("type").filter(|s| !s.is_empty()) {
                    Some(t) => t.clone(),
                    None => "cash_transaction".to_owned(),
                };
                let effective_at = attrs
                    .get("dateTime")
                    .or_else(|| attrs.get("settleDate"))
                    .or_else(|| attrs.get("reportDate"))
                    .and_then(|s| parse_flex_datetime(s));
                cur_currencies.insert(ccy.to_owned());
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    posting_id: posting_id.clone(),
                    amount: amount.clone(),
                    kind,
                    effective_at: effective_at.clone(),
                    order: None,
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    fact: view::AccountFact::PostingInputs {
                        posting: view::PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                acct,
                                "flex-cash",
                                &posting_id,
                            ]),
                            record_id: posting_id.clone(),
                            posting_id,
                            kind: "flex_cash_posting".to_owned(),
                            listing: Agreement::of(Scoped::of(b"ibkr account", acct.as_bytes())),
                            inputs: vec![("instructed_amount".to_owned(), amount)],
                            effective_at,
                            order_id: None,
                        },
                    },
                });
            }
            "Trade" => {
                row_seq += 1;
                let attrs = parse_xml_attrs(attr_body);
                if attrs
                    .get("levelOfDetail")
                    .is_some_and(|l| !l.is_empty() && l != "EXECUTION")
                {
                    continue;
                }
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let ccy = attrs
                    .get("currency")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "Trade missing currency"))?;
                let comm_ccy = match attrs.get("ibCommissionCurrency").filter(|s| !s.is_empty()) {
                    Some(c) => c.as_str(),
                    None => ccy,
                };
                let tx_id = attrs
                    .get("tradeID")
                    .or_else(|| attrs.get("transactionID"))
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let id_stem = match tx_id {
                    Some(id) => id.to_owned(),
                    None => format!("row-{row_seq}"),
                };
                let ib_exec_id = attrs
                    .get("ibExecID")
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let effective_at = attrs
                    .get("dateTime")
                    .or_else(|| attrs.get("tradeDate"))
                    .and_then(|s| parse_flex_datetime(s));
                cur_currencies.insert(ccy.to_owned());
                cur_currencies.insert(comm_ccy.to_owned());
                let push_flex_cash = |events: &mut Vec<Event>,
                                      pid: String,
                                      posting_ccy: &str,
                                      kind: &str,
                                      amount: Q| {
                    events.push(Event::CashPosting {
                        origin: ORIGIN.to_owned(),
                        account: acct.to_owned(),
                        asset: asset(posting_ccy),
                        posting_id: pid.clone(),
                        amount: amount.clone(),
                        kind: kind.to_owned(),
                        effective_at: effective_at.clone(),
                        order: None,
                    });
                    events.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: acct.to_owned(),
                        asset: asset(posting_ccy),
                        fact: view::AccountFact::PostingInputs {
                            posting: view::PostingInputs {
                                occurrence_id: crate::accounting::identity(&[
                                    ORIGIN,
                                    acct,
                                    "flex-trade",
                                    &pid,
                                ]),
                                record_id: pid.clone(),
                                posting_id: pid,
                                kind: "flex_cash_posting".to_owned(),
                                listing: Agreement::of(Scoped::of(
                                    b"ibkr account",
                                    acct.as_bytes(),
                                )),
                                inputs: vec![("instructed_amount".to_owned(), amount)],
                                effective_at: effective_at.clone(),
                                order_id: None,
                            },
                        },
                    });
                };
                if let Some(eid) = ib_exec_id {
                    // An execution with `ibExecID` is the same broker fill TWS states as
                    // `fill_p:<execId>` (principal) and `comm:<execId>` (commission). Using the
                    // same posting identities deduplicates multi-day Flex statements against live
                    // TWS executions while flagging any amount disagreement as an account
                    // conflict; omitting `flex_cash_posting` inputs avoids conflicting with TWS's
                    // `execution_principal` and `OrderFeeInputs` regardless of arrival order and
                    // preserves fee-schedule enforcement on desk-submitted orders.
                    let proceeds = match attrs.get("proceeds").filter(|s| !s.is_empty()) {
                        Some(pr) => Some(parse_q_str(ORIGIN, channel, "proceeds", pr)?),
                        None => None,
                    };
                    let ib_comm = match attrs.get("ibCommission").filter(|s| !s.is_empty()) {
                        Some(cm) => Some(parse_q_str(ORIGIN, channel, "ibCommission", cm)?),
                        None => None,
                    };
                    let taxes = match attrs.get("taxes").filter(|s| !s.is_empty()) {
                        Some(tx) => Some(parse_q_str(ORIGIN, channel, "taxes", tx)?),
                        None => None,
                    };
                    let net_cash = match attrs.get("netCash").filter(|s| !s.is_empty()) {
                        Some(nc) => Some(parse_q_str(ORIGIN, channel, "netCash", nc)?),
                        None => None,
                    };
                    if proceeds.is_none() && net_cash.is_some() {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            "Trade with ibExecID missing proceeds",
                        ));
                    }
                    let taxes_or_zero = match &taxes {
                        Some(tx) => tx.clone(),
                        None => Q::zero(),
                    };
                    if ccy == comm_ccy {
                        if let (Some(pr), Some(nc)) = (&proceeds, &net_cash) {
                            let expected = match &ib_comm {
                                Some(cm) => pr.add(cm).add(&taxes_or_zero),
                                None => pr.add(&taxes_or_zero),
                            };
                            if *nc != expected {
                                return Err(DecodeError::new(
                                    ORIGIN,
                                    channel,
                                    "Trade netCash disagrees with proceeds + ibCommission + taxes",
                                ));
                            }
                        }
                    }
                    if let Some(ref pr) = proceeds {
                        events.push(Event::CashPosting {
                            origin: ORIGIN.to_owned(),
                            account: acct.to_owned(),
                            asset: asset(ccy),
                            posting_id: format!("fill_p:{eid}"),
                            amount: pr.clone(),
                            kind: "fill_principal".to_owned(),
                            effective_at: effective_at.clone(),
                            order: None,
                        });
                    }
                    if let Some(ref cm) = ib_comm {
                        events.push(Event::CashPosting {
                            origin: ORIGIN.to_owned(),
                            account: acct.to_owned(),
                            asset: asset(comm_ccy),
                            posting_id: format!("comm:{eid}"),
                            amount: cm.clone(),
                            kind: "commission".to_owned(),
                            effective_at: effective_at.clone(),
                            order: None,
                        });
                    }
                    if let Some(ref tx) = taxes {
                        if !tx.is_zero() {
                            push_flex_cash(
                                &mut events,
                                format!("flex:trade_tax:{eid}"),
                                ccy,
                                "trade_tax",
                                tx.clone(),
                            );
                        }
                    }
                } else if ccy == comm_ccy {
                    if let Some(nc) = attrs.get("netCash").filter(|s| !s.is_empty()) {
                        let amount = parse_q_str(ORIGIN, channel, "netCash", nc)?;
                        push_flex_cash(
                            &mut events,
                            format!("flex:trade:{id_stem}"),
                            ccy,
                            "trade_net_cash",
                            amount,
                        );
                    }
                } else {
                    if let Some(pr) = attrs.get("proceeds").filter(|s| !s.is_empty()) {
                        let amount = parse_q_str(ORIGIN, channel, "proceeds", pr)?;
                        push_flex_cash(
                            &mut events,
                            format!("flex:trade_proceeds:{id_stem}"),
                            ccy,
                            "trade_proceeds",
                            amount,
                        );
                    }
                    if let Some(cm) = attrs.get("ibCommission").filter(|s| !s.is_empty()) {
                        let amount = parse_q_str(ORIGIN, channel, "ibCommission", cm)?;
                        if !amount.is_zero() {
                            push_flex_cash(
                                &mut events,
                                format!("flex:trade_comm:{id_stem}"),
                                comm_ccy,
                                "trade_commission",
                                amount,
                            );
                        }
                    }
                }
            }
            "Transfer" => {
                row_seq += 1;
                let attrs = parse_xml_attrs(attr_body);
                let Some(cash_str) = attrs.get("cashTransfer").filter(|s| !s.is_empty()) else {
                    continue;
                };
                let amount = parse_q_str(ORIGIN, channel, "cashTransfer", cash_str)?;
                if amount.is_zero() {
                    continue;
                }
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let ccy = attrs
                    .get("currency")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "Transfer missing currency")
                    })?;
                let tx_id = attrs
                    .get("transactionID")
                    .filter(|s| !s.is_empty())
                    .map(String::as_str);
                let posting_id = match tx_id {
                    Some(id) => format!("flex:transfer:{id}"),
                    None => format!("flex:transfer:row-{row_seq}"),
                };
                cur_currencies.insert(ccy.to_owned());
                let xfer_at = attrs
                    .get("dateTime")
                    .or_else(|| attrs.get("date"))
                    .and_then(|s| parse_flex_datetime(s));
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    posting_id: posting_id.clone(),
                    amount: amount.clone(),
                    kind: "transfer".to_owned(),
                    effective_at: xfer_at.clone(),
                    order: None,
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    fact: view::AccountFact::PostingInputs {
                        posting: view::PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                acct,
                                "flex-transfer",
                                &posting_id,
                            ]),
                            record_id: posting_id.clone(),
                            posting_id,
                            kind: "flex_cash_posting".to_owned(),
                            listing: Agreement::of(Scoped::of(b"ibkr account", acct.as_bytes())),
                            inputs: vec![("instructed_amount".to_owned(), amount)],
                            effective_at: xfer_at,
                            order_id: None,
                        },
                    },
                });
            }
            "InterestAccrual" => {
                row_seq += 1;
                let attrs = parse_xml_attrs(attr_body);
                let Some(int_str) = attrs
                    .get("interestAccrued")
                    .or_else(|| attrs.get("totalInterest"))
                    .filter(|s| !s.is_empty())
                else {
                    continue;
                };
                let amount = parse_q_str(ORIGIN, channel, "interestAccrued", int_str)?;
                if amount.is_zero() {
                    continue;
                }
                let acct = match attrs.get("accountId").filter(|s| !s.is_empty()) {
                    Some(a) => a.as_str(),
                    None => &cur_account,
                };
                let ccy = attrs
                    .get("currency")
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "InterestAccrual missing currency")
                    })?;
                cur_currencies.insert(ccy.to_owned());
                let int_pid = format!("flex:interest:{row_seq}");
                let int_at = attrs.get("toDate").and_then(|s| parse_flex_datetime(s));
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    posting_id: int_pid.clone(),
                    amount: amount.clone(),
                    kind: "interest_accrual".to_owned(),
                    effective_at: int_at.clone(),
                    order: None,
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: acct.to_owned(),
                    asset: asset(ccy),
                    fact: view::AccountFact::PostingInputs {
                        posting: view::PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                acct,
                                "flex-interest",
                                &int_pid,
                            ]),
                            record_id: int_pid.clone(),
                            posting_id: int_pid,
                            kind: "flex_cash_posting".to_owned(),
                            listing: Agreement::of(Scoped::of(b"ibkr account", acct.as_bytes())),
                            inputs: vec![("instructed_amount".to_owned(), amount)],
                            effective_at: int_at,
                            order_id: None,
                        },
                    },
                });
            }
            _ => {}
        }
    }

    if !saw_statement {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "IBKR Flex XML missing FlexStatement element",
        ));
    }

    flush_statement(
        &mut events,
        &cur_account,
        cur_base_currency.as_deref(),
        cur_saw_currency_cash_report,
        cur_base_summary_cash.take(),
        &mut cur_currencies,
        cur_saw_open_positions,
        cur_open_position_count,
    );
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::Path;

    /// An execution states its principal (bought debits, sold credits, scaled by the multiplier),
    /// its position, and its fee inputs with the role its lastLiquidity states; a contract that
    /// states no multiplier states no principal.
    #[test]
    fn an_execution_states_its_principal_position_and_fee_inputs_with_its_role() {
        use exact::num::{PosMag, Sign};
        let q = |numer: u64, denom: u64| {
            Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
        };
        let asset = usd_asset();
        let listing = listing_agreement("NHS_1226_790000_YES");
        let at = parse_rfc3339(ORIGIN, "2026-12-14T04:39:43Z").expect("an instant");
        let (qty, price, one) = (q(2, 1), q(56, 100), Q::one());
        let execution = |side, multiplier, last_liquidity| Execution {
            account: "U0",
            asset: &asset,
            listing: &listing,
            order_id: "perm:1",
            exec_id: "e1",
            side,
            qty: &qty,
            price: &price,
            multiplier,
            last_liquidity,
            effective_at: Some(&at),
        };
        let principal = |events: &[Event]| {
            events.iter().find_map(|event| {
                let Event::CashPosting { posting_id, amount, .. } = event else {
                    return None;
                };
                (posting_id == "fill_p:e1").then(|| amount.clone())
            })
        };
        let role = |events: &[Event]| {
            events.iter().find_map(|event| {
                let Event::AccountEvidence {
                    fact: view::AccountFact::OrderFeeInputs(inputs),
                    ..
                } = event
                else {
                    return None;
                };
                Some(inputs.role)
            })
        };
        let position = |events: &[Event]| {
            events.iter().find_map(|event| {
                let Event::PositionEvidence {
                    fact: view::PositionFact::Posting { quantity, .. },
                    ..
                } = event
                else {
                    return None;
                };
                Some(quantity.clone())
            })
        };
        for (side, last_liquidity, stated_role, cash, moved) in [
            (Side::Buy, Some(2), Some(view::TermRole::Taker), q(112, 100).neg(), q(2, 1)),
            (Side::Sell, Some(1), Some(view::TermRole::Maker), q(112, 100), q(2, 1).neg()),
            (Side::Buy, Some(3), None, q(112, 100).neg(), q(2, 1)),
            (Side::Buy, Some(0), None, q(112, 100).neg(), q(2, 1)),
            (Side::Buy, None, None, q(112, 100).neg(), q(2, 1)),
        ] {
            let events = execution_postings(&execution(side, Some(&one), last_liquidity));
            assert!(principal(&events) == Some(cash));
            assert!(role(&events) == Some(stated_role));
            assert!(position(&events) == Some(moved));
        }
        let hundred = q(100, 1);
        let events = execution_postings(&execution(Side::Buy, Some(&hundred), Some(2)));
        assert!(principal(&events) == Some(q(112, 1).neg()));
        let events = execution_postings(&execution(Side::Buy, None, Some(2)));
        assert!(principal(&events).is_none());
        assert!(position(&events) == Some(q(2, 1)));
    }

    #[test]
    fn only_requested_reportable_single_sale_is_external_evidence() {
        let mut fold = IbkrSessionFold::new();
        let request = |ticks: &str| Request::ReqMktData {
            req_id: 7,
            contract: ContractSpec {
                con_id: Some(757582345),
                local_symbol: Some("NHS_1226_790000_YES".into()),
                exchange: Some("FORECASTX".into()),
                ..ContractSpec::default()
            },
            generic_tick_list: ticks.into(),
            snapshot: false,
        }.to_v228_payload().unwrap();
        let tick = |kind, single| {
            let mut body = (PROTOBUF_MSG_ID_OFFSET + 46).to_be_bytes().to_vec();
            pb_put_int32(&mut body, 1, 7);
            pb_put_int32(&mut body, 2, kind);
            pb_put_str(&mut body, 3, &format!("0.56;10;1797120802196;21;0.53;{single}"));
            body
        };
        let mut live = (PROTOBUF_MSG_ID_OFFSET + 58).to_be_bytes().to_vec();
        pb_put_int32(&mut live, 1, 7);
        pb_put_int32(&mut live, 2, 1);
        for codes in ["233", "375", "233,375", "1375"] {
            fold.on_outbound(1,&request(codes));
            fold.decode_inbound("tws/v228","",1,&live).unwrap();
            for (kind,single) in [(77,true),(48,true),(77,false)] {
                let events = fold.decode_inbound("tws/v228","",1,&tick(kind,single)).unwrap();
                assert!(matches!(events.as_slice(),[Event::TradePrint {side:None,sending_ts:None,..}]));
                let eligible = matches!(codes,"375"|"233,375") && kind==77 && single;
                assert_eq!(fold.reportable.is_some(),eligible);
                if let Some(report) = fold.reportable {
                    assert_eq!((report.stream,report.request,report.event_wall_ns),(1,7,1797120802196000000));
                }
            }
            fold.decode_inbound("tws/v228","",2,&tick(77,true)).unwrap();
            assert!(fold.reportable.is_none());
            fold.close_stream(1);
            fold.decode_inbound("tws/v228","",1,&tick(77,true)).unwrap();
            assert!(fold.reportable.is_none());
        }
    }

    #[test]
    fn strike_is_optional_signed_and_scoped_to_the_underlier() {
        for raw in [None, Some("0"), Some("-500000"), Some("420.125")] {
            let contract = ContractSpec {
                con_id: Some(17),
                currency: Some("USD".into()),
                strike: raw.map(str::to_owned),
                right: Some("C".into()),
                ..ContractSpec::default()
            };
            let mut wire = MSG_CONTRACT_DATA.to_be_bytes().to_vec();
            pb_put_int32(&mut wire, 1, 7);
            pb_put_bytes(&mut wire, 2, &encode_contract_proto(&contract).unwrap());
            let read = |bytes: &[u8]| {
                let mut events = read(Reader::Tws, "tws/v228", "", bytes).unwrap();
                let Event::ListingDeclared { params, .. } = events.remove(0) else {
                    panic!("expected contract")
                };
                params
            };
            assert!(!read(&wire)
                .iter()
                .any(|p| p.quantity == term_quantity("strike_unit")));
            let mut details = Vec::new();
            pb_put_int32(&mut details, 6, 99);
            pb_put_str(&mut details, 20, "IND");
            pb_put_bytes(&mut wire, 3, &details);
            let terms = read(&wire);
            let strike = terms.iter().find(|p| p.quantity == term_quantity("strike"));
            let unit = terms
                .iter()
                .find(|p| p.quantity == term_quantity("strike_unit"));
            if let Some(raw) = raw {
                assert!(
                    strike.unwrap().value
                        == ParamValue::Scalar {
                            value: parse_q_str(ORIGIN, "tws", "strike", raw).unwrap(),
                        }
                );
                assert!(
                    matches!(&unit.unwrap().value, ParamValue::Quantity { quantity }
                    if quantity.id().registry() == b"ibkr underlier price" && quantity.id().code() == b"99")
                );
            } else {
                assert!(strike.is_none() && unit.is_none());
            }
        }
    }

    #[test]
    fn forecast_answers_require_the_current_scoped_publication_and_preserve_disagreement() {
        use crate::provenance::{load_scoped_bundle, DOCUMENT_ORIGIN};
        use view::{Stamp, View};

        // ContractData field 2 from alphard_ibkr_union, sequences 90169 and 78212.
        let call = decode_b64("CMaCsMcDEgVDRkJUQxoDT1BUIhwyMDI2MTIxMyAxNjoxNTowMCBVUy9DZW50cmFsKQAAAACAUOZAMgFDOQAAAAAAAPA/QglGT1JFQ0FTVFhSA1VTRFoYQ0ZCVENfMTIxMzI2MDBfNDU3MDBfWUVTYgVDRkJUQ6oBCDIwMjYxMjEz");
        let put = decode_b64("CNzal8cDEgVVSExHQRoDT1BUIggyMDI2MTIxMikAAAAAAABJQDIBUDkAAAAAAADwP0IJRk9SRUNBU1RYUgNVU0RaElVITEdBXzEyMTIyNl81MF9OT2IFVUhMR0GqAQgyMDI2MTIxMg==");
        let mut view = view::Folded::default();
        let stamp = Stamp {
            wall_ns: 1_797_134_400_000_000_000,
            monotonic_ns: 1,
        };
        let mut declare = |raw: &[u8]| {
            let mut wire = MSG_CONTRACT_DATA.to_be_bytes().to_vec();
            pb_put_int32(&mut wire, 1, 7);
            pb_put_bytes(&mut wire, 2, raw);
            let event = read(Reader::Tws, "tws/v228", "", &wire).unwrap().remove(0);
            let Event::ListingDeclared { listing, .. } = &event else {
                panic!("expected contract");
            };
            view.apply(view.cut_u64(), stamp, &event);
            listing.clone()
        };
        let yes = declare(&call);
        let no = declare(&put);
        let mut other = decode_contract_proto(&call).unwrap();
        other.local_symbol = Some("ordinary option".into());
        other.exchange = Some("SMART".into());
        let ordinary = declare(&encode_contract_proto(&other).unwrap());
        other.local_symbol = Some("non-option".into());
        other.exchange = Some("FORECASTX".into());
        other.sec_type = Some("FUT".into());
        let future = declare(&encode_contract_proto(&other).unwrap());

        let sides = |v: &View, id: &Agreement| {
            v.listing(id)
                .unwrap()
                .params
                .into_iter()
                .filter(|p| p.quantity == term_quantity("side"))
                .collect::<Vec<_>>()
        };
        let dir = crate::terms::locate_sources_dir().unwrap();
        let bundle = load_scoped_bundle(&dir, |_| false).unwrap();
        let document = "ibkr_api_event_contracts";
        for f in &bundle.frames {
            if f.origin == ORIGIN || (f.origin == DOCUMENT_ORIGIN && f.channel != document) {
                for event in crate::declared_frame(&f.origin, &f.channel, "", 1, &f.payload).unwrap()
                {
                    view.apply(view.cut_u64(), stamp, &event);
                }
            }
        }
        assert!(sides(&view, &yes).is_empty());
        let publish = |v: &mut view::Folded, bytes: &[u8]| {
            for event in crate::declared_frame(DOCUMENT_ORIGIN, document, "", 1, bytes).unwrap() {
                v.apply(v.cut_u64(), stamp, &event);
            }
        };
        let at = view.cut_u64();
        let source = bundle
            .frames
            .iter()
            .find(|f| f.channel == document)
            .unwrap();
        publish(&mut view, &source.payload);
        assert!(view
            .listing(&yes)
            .unwrap()
            .records
            .contains(&exact::num::Mag::from_u64(at)));
        assert!(sides(&view, &yes) == [param_sym("side", "YES")]);
        assert!(sides(&view, &no) == [param_sym("side", "NO")]);
        assert!(sides(&view, &ordinary).is_empty());
        assert!(sides(&view, &future).is_empty());

        for conid in [954990918, 954592604] {
            view.apply(
                view.cut_u64(),
                stamp,
                &Event::AgreementTerms {
                    agreement: contract_agreement(conid),
                    params: vec![param_sym("side", "NO")],
                },
            );
        }
        assert!(sides(&view, &no) == [param_sym("side", "NO")]);
        assert!(sides(&view, &yes) == [param_sym("side", "NO"), param_sym("side", "YES")]);
        publish(&mut view, b"superseded mapping");
        assert!(sides(&view, &yes) == [param_sym("side", "NO")]);
    }

    #[test]
    fn question_time_distinguishes_noon_midnight_and_folded_hours() {
        for (when, utc) in [
            ("December 13, 2026 at 12 AM CT", "2026-12-13T06:00:00Z"),
            ("June 1, 2026 at 12 PM CT", "2026-06-01T17:00:00Z"),
            ("June 1, 2026 at 1:15 AM CT", "2026-06-01T06:15:00Z"),
        ] {
            let text = format!("Will Bitcoin's price be at or above $45,700 on {when}? (BTC)");
            assert!(
                question_instant(&text).unwrap().ticks_ns()
                    == parse_rfc3339(ORIGIN, utc).unwrap().ticks_ns()
            );
        }
        for when in [
            "December 13, 2026",
            "December 13, 2026 at 1 PM",
            "March 14, 2027 at 2 AM CT",
            "November 7, 2027 at 1 AM CT",
        ] {
            assert!(question_instant(&format!("Price on {when}?")).is_none());
        }
    }

    #[test]
    fn last_trade_uses_the_exchange_zone_and_requires_a_unique_instant() {
        for (local, utc) in [
            ("20270127 13:00:00 US/Central", "2027-01-27T19:00:00Z"),
            ("20270727 13:00:00 US/Central", "2027-07-27T18:00:00Z"),
        ] {
            assert!(
                last_trade_instant(local).expect("zoned close").ticks_ns()
                    == parse_rfc3339(ORIGIN, utc).expect("UTC close").ticks_ns()
            );
        }
        for incomplete in [
            "202701",
            "20270127",
            "20270127 13:00:00",
            "20270314 02:30:00 US/Central",
            "20271107 01:30:00 US/Central",
        ] {
            assert!(last_trade_instant(incomplete).is_none());
        }
    }

    fn decode_b64(input: &str) -> Vec<u8> {
        let mut out = Vec::new();
        let mut buf: u32 = 0;
        let mut bits: u32 = 0;
        for b in input.bytes() {
            let val = match b {
                b'A'..=b'Z' => b - b'A',
                b'a'..=b'z' => b - b'a' + 26,
                b'0'..=b'9' => b - b'0' + 52,
                b'+' => 62,
                b'/' => 63,
                b'=' | b'\n' | b'\r' | b' ' | b'\t' => continue,
                other => panic!("invalid base64 byte {other}"),
            };
            buf = (buf << 6) | u32::from(val);
            bits += 6;
            if bits >= 8 {
                bits -= 8;
                out.push(u8::try_from((buf >> bits) & 0xFF).expect("byte"));
            }
        }
        out
    }

    fn decode_hex(input: &str) -> Vec<u8> {
        let bytes = input.as_bytes();
        assert_eq!(bytes.len() % 2, 0);
        let mut out = Vec::with_capacity(bytes.len() / 2);
        let nib = |b: u8| -> u8 {
            match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                other => panic!("invalid hex byte {other}"),
            }
        };
        let mut i = 0;
        while i < bytes.len() {
            out.push((nib(bytes[i]) << 4) | nib(bytes[i + 1]));
            i += 2;
        }
        out
    }

    #[test]
    fn buying_power_and_settled_cash_are_private_per_currency_on_both_wire_paths() {
        // Reproduce both recorded protobuf frames before mutating their tag,
        // currency, account and value fields. No outside account required.
        let root =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/ibkr/account");
        let mut view = view::Folded::default();
        let mut seq = 0;
        for (file, summary) in [
            ("tws_v228_account_summary.json", true),
            ("tws_v228_account_value.json", false),
        ] {
            let input: serde_json::Value =
                serde_json::from_slice(&fs::read(root.join(file)).unwrap()).unwrap();
            let raw = decode_b64(input["payload_b64"].as_str().unwrap());
            let fields = &input["decoded_wire_fields"];
            let encode = |name: &str, ccy: &str, account: &str, value: &str| {
                let mut data = raw[..4].to_vec();
                if summary {
                    pb_put_int32(&mut data, 1, 9001);
                    pb_put_str(&mut data, 2, account);
                    pb_put_str(&mut data, 3, name);
                    pb_put_str(&mut data, 4, value);
                    pb_put_str(&mut data, 5, ccy);
                } else {
                    pb_put_str(&mut data, 1, name);
                    pb_put_str(&mut data, 2, value);
                    pb_put_str(&mut data, 3, ccy);
                    pb_put_str(&mut data, 4, account);
                }
                data
            };
            let tag = if summary { "tag" } else { "key" };
            let account = fields["account"].as_str().unwrap();
            assert_eq!(
                raw,
                encode(
                    fields[tag].as_str().unwrap(),
                    "USD",
                    account,
                    fields["value"].as_str().unwrap()
                )
            );
            assert!(matches!(
                read(Reader::Tws, "tws/v228", account, &raw).unwrap().as_slice(),
                [Event::BalanceAttested { .. }]
            ));
            for (acct, ccy, name, value) in [
                (account, "USD", "BuyingPower", "110.01"),
                (account, "USD", "SettledCash", "-5.00001"),
                (account, "EUR", "BuyingPower", "20.5"),
                ("other", "EUR", "BuyingPower", "12.0"),
                (account, "BASE", "SettledCash", "30"),
            ] {
                let bytes = encode(name, ccy, acct, value);
                let events = IbkrSessionFold::new()
                    .decode_inbound("tws/v228", "external", 1, &bytes)
                    .unwrap();
                assert!(
                    matches!(events.as_slice(),[Event::AccountTerms{origin,account,..}] if origin==ORIGIN && account==acct)
                );
                view.apply(
                    seq,
                    view::Stamp {
                        wall_ns: seq,
                        monotonic_ns: seq,
                    },
                    &events[0],
                );
                seq += 1;
                let scope = Agreement::of(Scoped::of(b"ibkr account currency", ccy.as_bytes()));
                assert!(
                    view.account_term_scalar(ORIGIN, acct, &scope, name.as_bytes())
                        == Some(parse_q_str(ORIGIN, "tws/v228", name, value).unwrap())
                );
            }
            assert!(read(
                Reader::Tws, "tws/v228",
                account,
                &encode("BuyingPower", "", account, "1")
            )
            .is_err());
            assert!(read(Reader::Tws, "tws/v228", "", &encode("SettledCash", "EUR", "", "1")).is_err());
        }
        assert_eq!(view.account_terms_len(), 4);
        assert!(view.market.stream_ticks().is_empty() && view.accounts().is_empty());
    }

    #[test]
    fn archived_preview_requires_matching_native_request_and_is_never_an_order(){
        use view::state::keeper::Report;
        let read=|file:&str|{
            let path=Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/ibkr").join(file);
            let v:serde_json::Value=serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
            decode_b64(v["payload_b64"].as_str().unwrap())
        };
        let roster=read("tws_v228_frame_0.json");
        let payload=read("tws_v228_open_order_whatif.json");
        let TwsMessage::OpenOrder(reply)=decode_v228(&payload).unwrap() else {unreachable!()};
        let stamp=|n|view::Stamp{wall_ns:1_797_000_000_000_000_000+n,monotonic_ns:n};
        for case in 0..9 {
            let mut s=IbkrSessionFold::new();
            s.reports.at(Some((0,15)),1,stamp(1));
            s.decode_inbound("tws/v228","",7,&roster).unwrap();
            let _=s.reports.take();
            let c=ContractSpec{con_id:if case==1{Some(1)}else{reply.contract.con_id},exchange:reply.contract.exchange.clone(),currency:reply.contract.currency.clone(),..ContractSpec::default()};
            let req=Request::PlaceOrder{
                order_id:18,contract:c,action:if case==2{OrderAction::Sell}else{OrderAction::Buy},order_type:"LMT".into(),
                total_quantity_decimal:if case==3{"11"}else{"10"}.into(),
                limit_price_decimal:Some(if case==4{"0.49"}else{"0.50"}.into()),tif:"DAY".into(),
                account:if case==5{Some("foreign".into())}else{None},order_ref:reply.order.order_ref.clone(),what_if:true,
            };
            s.reports.at(Some((0,15)),2,stamp(2));
            if case!=6 {s.on_outbound(7,&req.to_v228_payload().unwrap());}
            let _=s.reports.take();
            s.reports.at(Some((0,15)),3,stamp(if case==7{1}else{3}));
            let events=s.decode_inbound("tws/v228","",if case==8{8}else{7},&payload).unwrap();
            assert!(!events.iter().any(|e|matches!(e,Event::OrderState{..}|Event::Fill{..}|Event::CashPosting{..}|Event::OrderSubmitted{..})));
            let (_,mut deliveries)=s.reports.take();
            if case==0 {
                let Report::Preview(p)=deliveries.pop().expect("matched preview").report else {unreachable!()};
                assert_eq!(p.window.request.seq,2);assert_eq!(p.window.end.seq,3);
                assert!(p.quantity==Q::from_u64(10)&&p.fee==Some(parse_q_str(ORIGIN,"test","fee","0.10").unwrap()));
                assert!(p.fee_currency==Some(p.asset));
            }else{assert!(deliveries.is_empty(),"mismatched preview {case}");}
        }
    }

    #[test]
    fn ported_ibkr_tws_grammar_decodes_all_21_archived_fixtures_and_roundtrips_requests() {
        let fixtures_root =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence/fixtures/ibkr");

        // 1. Handshake encode + decode (v187 & v228)
        let hs_wire = encode_handshake(228, 228, true).expect("handshake");
        assert_eq!(&hs_wire[..4], b"API\0");
        assert_eq!(&hs_wire[8..], b"v228..228 +PACEAPI");
        for (name, ver) in [
            ("tws_v187_handshake.json", 187u32),
            ("tws_v228_handshake.json", 228u32),
        ] {
            let v: serde_json::Value =
                serde_json::from_slice(&fs::read(fixtures_root.join(name)).expect(name))
                    .expect("json");
            let raw = decode_b64(v["payload_b64"].as_str().expect("b64"));
            let reply = decode_handshake(&raw).expect("decode handshake");
            assert_eq!(reply.server_version, ver);
            assert!(!reply.connection_time.is_empty());
        }

        // 2. Legacy v187 NUL-delimited text frames
        for name in [
            "tws_v187_frame_0.json",
            "tws_v187_frame_1.json",
            "tws_v187_frame_2.json",
        ] {
            let v: serde_json::Value =
                serde_json::from_slice(&fs::read(fixtures_root.join(name)).expect(name))
                    .expect("json");
            let raw = decode_b64(v["payload_b64"].as_str().expect("b64"));
            let _ = decode_v187_text(&raw).expect("decode v187 text");
        }

        // 3. All v228 protobuf fixtures (live market depth, whatIfOrder, ticks, mdt, account, fills, positions)
        let proto_fixtures = [
            "tws_v228_frame_0.json",
            "tws_v228_frame_1.json",
            "tws_v228_frame_2.json",
            "tws_v228_mdt_delayed.json",
            "tws_v228_mdt_live.json",
            "tws_v228_mkt_depth.json",
            "tws_v228_open_order_whatif.json",
            "tws_v228_tick_price.json",
            "tws_v228_tick_size.json",
            "tws_v228_tick_string.json",
            "account/tws_v228_account_summary.json",
            "account/tws_v228_account_value.json",
            "account/tws_v228_execution_details.json",
            "account/tws_v228_order_status.json",
            "account/tws_v228_position.json",
        ];
        for rel in proto_fixtures {
            let v: serde_json::Value =
                serde_json::from_slice(&fs::read(fixtures_root.join(rel)).expect(rel))
                    .expect("json");
            let raw = decode_b64(v["payload_b64"].as_str().expect("b64"));
            let msg = decode_v228(&raw).expect(rel);
            let evs = read(Reader::Tws, "ibkr/tws-api", "DUR416015", &raw).expect(rel);
            match rel {
                "tws_v228_open_order_whatif.json" => {
                    let TwsMessage::OpenOrder(oo) = msg else {
                        panic!("expected OpenOrder");
                    };
                    let OpenOrderMsg {
                        order_id,
                        contract,
                        order,
                        order_state,
                        ..
                    } = *oo;
                    assert_eq!(order_id, Some(18));
                    assert_eq!(contract.exchange.as_deref(), Some("FORECASTX"));
                    assert_eq!(
                        contract.local_symbol.as_deref(),
                        Some("CFBTC_12072616_46500_YES")
                    );
                    assert_eq!(order.action.as_deref(), Some("BUY"));
                    assert_eq!(order.total_quantity.as_deref(), Some("10"));
                    assert_eq!(order.limit_price.as_deref(), Some("0.5"));
                    assert!(order.what_if);
                    assert_eq!(order_state.commission_and_fees.as_deref(), Some("0.1"));
                    assert_eq!(
                        evs.len(),
                        2,
                        "whatIf emits ListingDeclared + private keeper margin AccountTerms without live OrderState"
                    );
                    assert!(matches!(evs[0], Event::ListingDeclared { .. }));
                    assert!(matches!(evs[1], Event::AccountTerms { .. }));
                }
                "tws_v228_mkt_depth.json" => {
                    let TwsMessage::MarketDepth {
                        req_id,
                        price,
                        size,
                        ..
                    } = msg
                    else {
                        panic!("expected MarketDepth");
                    };
                    assert_eq!(req_id, 16);
                    assert_eq!(price.as_deref(), Some("0.53"));
                    assert_eq!(size.as_deref(), Some("900"));
                }
                "account/tws_v228_execution_details.json" => {
                    let [Event::ListingDeclared { .. }, Event::AccountEvidence {
                        fact:
                            view::AccountFact::SeparateCommission {
                                trade_id,
                                posting_id,
                            },
                        ..
                    }, Event::Fill {
                        origin,
                        account,
                        asset,
                        trade_id: id,
                        order_id,
                        ..
                    }, beside @ ..] = evs.as_slice()
                    else {
                        panic!("ExecutionDetails must identify its separate commission and fill");
                    };
                    assert_eq!(trade_id, id);
                    assert_eq!(posting_id, &format!("comm:{id}"));
                    // Beside the fill: the commission's fee inputs under its posting, the
                    // position it moves, and the principal where the contract states its
                    // multiplier.
                    assert!(beside.iter().any(|event| matches!(event, Event::AccountEvidence {
                        fact: view::AccountFact::OrderFeeInputs(inputs), ..
                    } if inputs.posting_id == *posting_id && inputs.record_id == *id)));
                    assert!(beside.iter().any(|event| matches!(event, Event::PositionEvidence {
                        fact: view::PositionFact::Posting { posting_id: moved, .. }, ..
                    } if *moved == format!("position:{id}"))));
                    let principals = beside
                        .iter()
                        .filter(|event| matches!(event, Event::CashPosting { posting_id: principal, .. } if *principal == format!("fill_p:{id}")))
                        .count();
                    // Counterfactual commission and receipt ordering around the
                    // original execution. No report must not mean zero fee.
                    let post = Event::CashPosting {
                        origin: origin.clone(),
                        account: account.clone(),
                        asset: asset.clone(),
                        posting_id: posting_id.clone(),
                        amount: Q::one().neg(),
                        kind: "commission".into(),
                        effective_at: None,
                        order: None,
                    };
                    for early in [false, true] {
                        let stamp = view::Stamp {
                            monotonic_ns: 1,
                            wall_ns: 1,
                        };
                        let mut v = view::Folded::default();
                        if early {
                            v.apply(1, stamp, &post);
                        }
                        for event in &evs {
                            v.apply(2, stamp, event);
                        }
                        if !early {
                            assert!(v
                                .account(origin, account, asset)
                                .unwrap()
                                .reported_commission(id)
                                .is_none());
                        }
                        v.apply(3, stamp, &post);
                        let ledger = v.account(origin, account, asset).unwrap();
                        assert!(ledger.reported_commission(id) == Some(Q::one()));
                        assert_eq!(
                            ledger.execution_postings.get(posting_id),
                            Some(&(order_id.clone(), id.clone()))
                        );
                        assert_eq!(ledger.postings.len(), 1 + principals);
                    }
                }
                "account/tws_v228_position.json" => {
                    let TwsMessage::Position {
                        contract, position, ..
                    } = msg
                    else {
                        panic!("expected Position");
                    };
                    assert!(
                        contract.currency.is_none(),
                        "retained native position has no quote currency"
                    );
                    assert_eq!(position.as_deref(), Some("5"), "retained native quantity");
                    let expected = parse_q_str(
                        ORIGIN,
                        "ibkr/tws-api",
                        "Position.position",
                        position.as_deref().expect("native position quantity"),
                    )
                    .expect("exact native quantity");
                    assert!(evs
                        .iter()
                        .any(|event| matches!(event, Event::PositionAttested {
                        asset: None, qty, ..
                    } if qty == &expected)));
                    assert!(
                        !evs.iter().any(|event| matches!(
                            event,
                            Event::StreamTick { .. } | Event::OfficialRelease { .. }
                        )),
                        "private native holdings never become predictive reports"
                    );
                }
                _ => {}
            }
        }

        // 4. Live captured history_window.json (all sent & received frames decode cleanly!)
        let hw: serde_json::Value = serde_json::from_slice(
            &fs::read(fixtures_root.join("account/tws_v228_history_window.json")).expect("hw"),
        )
        .expect("json");
        let frames = hw["frames"].as_array().expect("frames");
        assert_eq!(frames.len(), 22);
        for f in frames {
            let kind = f["kind"].as_str().expect("kind");
            let raw = decode_hex(f["hex"].as_str().expect("hex"));
            match kind {
                "client_opening" => assert_eq!(&raw[..4], b"API\0"),
                "handshake" => {
                    let hs = decode_handshake(&raw).expect("hw handshake");
                    assert_eq!(hs.server_version, 228);
                }
                "session_unit" | "sent" => {
                    let _ = decode_sent_v228(&raw).expect("decode sent frame");
                }
                "received" => {
                    let _ = decode_v228(&raw).expect("decode received frame");
                    let _ = read(Reader::Tws, "ibkr/tws-api", "U00000000", &raw).expect("fold received");
                }
                other => panic!("unexpected frame kind {other}"),
            }
        }

        // 5. Outbound PlaceOrder & CancelOrder round-trip exact equality
        let place = Request::PlaceOrder {
            order_id: 18,
            contract: ContractSpec {
                con_id: Some(953_021_561),
                symbol: Some("CFBTC".to_owned()),
                sec_type: Some("OPT".to_owned()),
                last_trade_date_or_contract_month: Some("20261207".to_owned()),
                strike: Some("46500".to_owned()),
                right: Some("C".to_owned()),
                multiplier: Some("1".to_owned()),
                exchange: Some("FORECASTX".to_owned()),
                primary_exch: None,
                currency: Some("USD".to_owned()),
                local_symbol: Some("CFBTC_12072616_46500_YES".to_owned()),
                trading_class: Some("CFBTC".to_owned()),
                include_expired: false,
                combo_legs: Vec::new(),
            },
            action: OrderAction::Buy,
            order_type: "LMT".to_owned(),
            total_quantity_decimal: "10".to_owned(),
            limit_price_decimal: Some("0.5".to_owned()),
            tif: "DAY".to_owned(),
            account: Some("DUR416015".to_owned()),
            order_ref: Some("sa-ibkr-18".to_owned()),
            what_if: false,
        };
        assert_eq!(place.operation_kind(), OperationKind::CreateOrder);
        let wire = place.to_v228_payload().expect("encode PlaceOrder");
        assert_eq!(decode_sent_v228(&wire).expect("decode PlaceOrder"), place);

        let cancel = Request::CancelOrder { order_id: 18 };
        assert_eq!(cancel.operation_kind(), OperationKind::CancelOrder);
        let cwire = cancel.to_v228_payload().expect("encode CancelOrder");
        assert_eq!(
            decode_sent_v228(&cwire).expect("decode CancelOrder"),
            cancel
        );
    }

    #[test]
    fn decode_flex_statement_reproduces_live_ibkr_59_usd_and_rejects_fail_xml() {
        let live_shaped = br#"<FlexQueryResponse queryName="SemArbInception" type="AF">
<FlexStatements count="1">
<FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261210" period="YearToDate" whenGenerated="20261211;174402">
<Trades />
<CashTransactions>
<CashTransaction currency="USD" amount="10" type="Deposits/Withdrawals" description="ADJUSTMENT: PROMOTION" dateTime="20261204;230919" transactionID="44698300649" />
<CashTransaction currency="USD" amount="49" type="Deposits/Withdrawals" description="CASH RECEIPTS / ELECTRONIC FUND TRANSFERS" dateTime="20261204;232056" transactionID="44700162376" />
</CashTransactions>
<InterestAccruals />
<Transfers />
</FlexStatement>
</FlexStatements>
</FlexQueryResponse>"#;
        let evs = read(Reader::FlexStatement, "flex/statement", "", live_shaped).expect("decode flex xml");
        let mut sum = Q::zero();
        for ev in &evs {
            match ev {
                Event::CashPosting {
                    account,
                    amount,
                    posting_id,
                    ..
                } => {
                    assert_eq!(account, "U30490765");
                    assert!(
                        posting_id == "flex:cash:44698300649"
                            || posting_id == "flex:cash:44700162376"
                    );
                    sum = sum.add(amount);
                }
                Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::VenueTermDeclared(_)
                | Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::Determination { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::AccountSourceServed { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. } => {}
            }
        }
        assert!(sum == Q::from_u64(59));

        // Adversarial controls: Fail status and non-Flex XML MUST fail closed!
        assert!(read(
            Reader::FlexStatement, "flex/statement",
            "",
            b"<FlexStatementResponse><Status>Fail</Status><ErrorCode>1012</ErrorCode></FlexStatementResponse>"
        )
        .is_err());
        assert!(read(Reader::FlexStatement, "flex/statement", "", b"<OtherXml />").is_err());

        // An empty `<OpenPositions>` states that the account held nothing when the period closed:
        // the statement's term, never the account's inventory now.
        let with_date_opened = br#"<FlexQueryResponse queryName="Ledger" type="AF">
<FlexStatements count="1">
<FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261210" period="YearToDate" whenGenerated="20261211;233704">
<AccountInformation dateOpened="20261204" />
<OpenPositions>
</OpenPositions><Trades>
</Trades><CashTransactions>
<CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" description="ADJUSTMENT: PROMOTION" symbol="" amount="10" currency="USD" accountId="U30490765" transactionID="44698300649" />
<CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" description="CASH RECEIPTS / ELECTRONIC FUND TRANSFERS" symbol="" amount="49" currency="USD" accountId="U30490765" transactionID="44700162376" />
</CashTransactions><InterestAccruals>
</InterestAccruals>
<Transfers>
</Transfers>
</FlexStatement>
</FlexStatements>
</FlexQueryResponse>"#;
        let evs_inc = read(Reader::FlexStatement, "flex/statement", "", with_date_opened).expect("decode statement xml");
        let period_term = |events: &[Event], name: &str, value: Q| {
            events.iter().any(|ev| matches!(
                ev,
                Event::AccountTerms { account, params, .. }
                    if account == "U30490765"
                        && params.iter().any(|param| {
                            param.quantity == Quantity::of(Scoped::of(b"term", name.as_bytes()))
                                && param.value == ParamValue::Scalar { value: value.clone() }
                        })
            ))
        };
        let states_now = |events: &[Event]| {
            events.iter().any(|ev| matches!(
                ev,
                Event::BalanceAttested { .. }
                    | Event::PositionAttested { .. }
                    | Event::PositionEvidence {
                        fact: view::PositionFact::Inventory { .. },
                        ..
                    }
            ))
        };
        assert!(
            period_term(&evs_inc, "ending positions", Q::zero()) && !states_now(&evs_inc),
            "an empty <OpenPositions> is the period's closing inventory, the statement's term"
        );

        // Positive real-shape single-currency IBKR Flex: `<CashReportCurrency currency="BASE_SUMMARY"
        // levelOfDetail="BaseCurrency" endingCash="59"/>` + `<AccountInformation currency="USD"/>`
        // with zero foreign-currency rows states the period's closing cash in USD, 59.
        let live_base_summary = br#"<FlexQueryResponse queryName="Ledger" type="AF">
<FlexStatements count="1">
<FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261211" period="YearToDate">
<AccountInformation dateOpened="20261204" accountId="U30490765" currency="USD" accountType="Individual" accountCapabilities="Margin" ibEntity="IBLLC-US" />
<CashReport>
<CashReportCurrency accountId="U30490765" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="59" />
</CashReport>
<OpenPositions />
<CashTransactions>
<CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U30490765" transactionID="44698300649" />
<CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U30490765" transactionID="44700162376" />
</CashTransactions>
</FlexStatement>
</FlexStatements>
</FlexQueryResponse>"#;
        let evs_base =
            read(Reader::FlexStatement, "flex/statement", "", live_base_summary).expect("decode base summary");
        assert!(
            period_term(&evs_base, "ending cash USD", Q::from_u64(59)) && !states_now(&evs_base),
            "single-currency BaseCurrency endingCash is the period's closing cash in USD, a term"
        );

        // Adversarial multi-currency control: `BASE_SUMMARY` MUST NOT coerce FX-aggregated balance
        // into USD when a foreign currency (`EUR`) appears in the same statement!
        let multi_ccy_base_summary = br#"<FlexQueryResponse queryName="Ledger" type="AF">
<FlexStatements count="1">
<FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261211" period="YearToDate">
<AccountInformation dateOpened="20261204" accountId="U30490765" currency="USD" />
<CashReport>
<CashReportCurrency accountId="U30490765" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="59" />
</CashReport>
<OpenPositions />
<CashTransactions>
<CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="EUR" accountId="U30490765" transactionID="fx1" />
</CashTransactions>
</FlexStatement>
</FlexStatements>
</FlexQueryResponse>"#;
        let evs_multi = read(Reader::FlexStatement, "flex/statement", "", multi_ccy_base_summary).expect("decode multi");
        assert!(
            !period_term(&evs_multi, "ending cash USD", Q::from_u64(59)) && !states_now(&evs_multi),
            "a multi-currency BASE_SUMMARY is not the closing cash of any one currency"
        );
    }

    #[test]
    fn flex_trade_with_ib_exec_id_deduplicates_principal_and_commission_and_rejects_ambiguous_net_cash()
    {
        use exact::num::{PosMag, Sign};
        let q = |numer: u64, denom: u64| {
            Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
        };
        let xml = br#"<FlexQueryResponse queryName="Ledger" type="AF">
<FlexStatements count="1">
<FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261214" period="YearToDate">
<Trades>
<Trade accountId="U30490765" currency="USD" tradeID="9000001" ibExecID="000187fc.6b1f22e4.01.01" dateTime="20261213;233804" proceeds="-0.56" taxes="0" ibCommission="-0.01" ibCommissionCurrency="USD" netCash="-0.57" levelOfDetail="EXECUTION" />
<Trade accountId="U30490765" currency="USD" tradeID="9000002" ibExecID="exec-taxed" dateTime="20261214;043804 UTC" proceeds="-100" taxes="-0.50" ibCommission="-1" ibCommissionCurrency="USD" netCash="-101.50" levelOfDetail="EXECUTION" />
<Trade accountId="U30490765" currency="USD" tradeID="9000003" dateTime="20261213;233804 EST" netCash="-2.50" levelOfDetail="EXECUTION" />
</Trades>
</FlexStatement>
</FlexStatements>
</FlexQueryResponse>"#;
        let evs = read(Reader::FlexStatement, "flex/statement", "", xml).expect("decode trades");
        let expected_utc = parse_rfc3339("ibkr", "2026-12-14T04:38:04Z").expect("utc");
        let mut postings: BTreeMap<String, (Q, Option<UtcInstant>)> = BTreeMap::new();
        let mut inputs_for: Vec<String> = Vec::new();
        for ev in &evs {
            if let Event::CashPosting {
                posting_id,
                amount,
                effective_at,
                ..
            } = ev
            {
                postings.insert(posting_id.clone(), (amount.clone(), effective_at.clone()));
            } else if let Event::AccountEvidence {
                fact: view::AccountFact::PostingInputs { posting },
                ..
            } = ev
            {
                inputs_for.push(posting.posting_id.clone());
            }
        }
        assert_eq!(postings.len(), 6);
        assert!(
            postings.get("fill_p:000187fc.6b1f22e4.01.01")
                == Some(&(q(56, 100).neg(), Some(expected_utc.clone())))
        );
        assert!(
            postings.get("comm:000187fc.6b1f22e4.01.01")
                == Some(&(q(1, 100).neg(), Some(expected_utc.clone())))
        );
        assert!(
            postings.get("fill_p:exec-taxed") == Some(&(q(100, 1).neg(), Some(expected_utc.clone())))
        );
        assert!(
            postings.get("comm:exec-taxed") == Some(&(q(1, 1).neg(), Some(expected_utc.clone())))
        );
        assert!(
            postings.get("flex:trade_tax:exec-taxed")
                == Some(&(q(50, 100).neg(), Some(expected_utc.clone())))
        );
        assert!(
            postings.get("flex:trade:9000003") == Some(&(q(250, 100).neg(), Some(expected_utc)))
        );
        // Only tax and non-ibExecID trades emit `flex_cash_posting` inputs; TWS-matched postings do not.
        inputs_for.sort();
        assert_eq!(
            inputs_for,
            vec![
                "flex:trade:9000003".to_owned(),
                "flex:trade_tax:exec-taxed".to_owned()
            ]
        );

        // Adversarial 1: `ibExecID` present with `netCash` but missing `proceeds` MUST fail closed.
        let missing_proceeds = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765"><Trades><Trade accountId="U30490765" currency="USD" tradeID="1" ibExecID="e3" netCash="-0.57" levelOfDetail="EXECUTION" /></Trades></FlexStatement></FlexStatements></FlexQueryResponse>"#;
        assert!(read(Reader::FlexStatement, "flex/statement", "", missing_proceeds).is_err());

        // Adversarial 2: `ibExecID` present, `ibCommission` omitted while `netCash != proceeds`.
        let missing_comm = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765"><Trades><Trade accountId="U30490765" currency="USD" tradeID="2" ibExecID="e4" proceeds="-0.56" netCash="-0.57" levelOfDetail="EXECUTION" /></Trades></FlexStatement></FlexStatements></FlexQueryResponse>"#;
        assert!(read(Reader::FlexStatement, "flex/statement", "", missing_comm).is_err());

        // Adversarial 3: unrecognized timezone suffix returns None (never coerced to UTC).
        assert!(parse_flex_datetime("20261213;233804 MARS").is_none());
    }

    fn market_fixture(file: &str) -> Vec<u8> {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../rows/evidence/fixtures/ibkr")
            .join(file);
        let f: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        decode_b64(f["payload_b64"].as_str().unwrap())
    }
    #[test]
    fn native_depth_shifts_aggregate_rows_and_preserve_the_base() {
        let mut s = IbkrSessionFold::new();
        let req = Request::ReqMktDepth {
            req_id: 16,
            contract: ContractSpec {
                con_id: Some(757582345),
                exchange: Some("FORECASTX".into()),
                ..Default::default()
            },
            num_rows: 10,
            is_smart_depth: false,
        };
        s.on_outbound(1, &req.to_v228_payload().unwrap());
        let row = |pos, op, px, size| {
            let mut body = Vec::new();
            pb_put_int32(&mut body, 1, pos);
            pb_put_int32(&mut body, 2, op);
            pb_put_int32(&mut body, 3, 1);
            pb_put_double(&mut body, 4, px);
            pb_put_str(&mut body, 5, size);
            let mut f = MSG_MARKET_DEPTH.to_be_bytes().to_vec();
            pb_put_int32(&mut f, 1, 16);
            pb_put_bytes(&mut f, 2, &body);
            f
        };
        let base = market_fixture("tws_v228_mkt_depth.json");
        assert_eq!(row(0, 0, 0.53, "900"), base);
        let mut decode = |buf: &[u8]| s.decode_inbound("tws/v228", "", 1, buf);
        assert!(
            matches!(decode(&base).unwrap().as_slice(),[Event::BookSnapshot{bids,..}] if bids[0].qty==Q::from_u64(900))
        );
        for (op, total) in [
            (row(0, 0, 0.53, "20"), 920),
            (row(1, 1, 0.53, "30"), 50),
            (row(0, 2, 0., "0"), 30),
        ] {
            assert!(
                matches!(decode(&op).unwrap().as_slice(),[Event::BookUpdates{updates,..}] if updates.len()==1 && updates[0].qty==Q::from_u64(total))
            );
        }
        assert!(decode(&row(1, 2, 0., "0")).is_err());
        let cancel = Request::CancelMktDepth {
            req_id: 16,
            is_smart_depth: false,
        }
        .to_v228_payload()
        .unwrap();
        assert!(matches!(
            s.on_outbound(1, &cancel),
            Some((_, BookExtent::Full))
        ));
        assert!(s
            .decode_inbound("tws/v228", "", 1, &base)
            .unwrap()
            .is_empty());
    }
    #[test]
    fn native_top_requires_live_type_and_uses_tickprice_embedded_size() {
        let mut s = IbkrSessionFold::new();
        let req = Request::ReqMktData {
            req_id: 15,
            contract: ContractSpec {
                con_id: Some(757582345),
                exchange: Some("FORECASTX".into()),
                ..Default::default()
            },
            generic_tick_list: String::new(),
            snapshot: false,
        };
        s.on_outbound(1, &req.to_v228_payload().unwrap());
        let mut decode = |buf: &[u8]| s.decode_inbound("tws/v228", "", 1, buf).unwrap();
        let tick = market_fixture("tws_v228_tick_price.json");
        assert!(decode(&tick).is_empty());
        let mode = |n| {
            let mut f = MSG_MARKET_DATA_TYPE.to_be_bytes().to_vec();
            pb_put_int32(&mut f, 1, 15);
            pb_put_int32(&mut f, 2, n);
            f
        };
        decode(&mode(1));
        assert!(
            matches!(decode(&tick).as_slice(),[Event::BookSnapshot{extent:BookExtent::Top,bids,..}] if bids[0].qty==Q::from_u64(700))
        );
        assert!(
            matches!(decode(&mode(3)).as_slice(),[Event::BookSnapshot{bids,asks,..}] if bids.is_empty() && asks.is_empty())
        );
        assert!(decode(&tick).is_empty());
        decode(&mode(1));
        let mut no_qty = MSG_TICK_PRICE.to_be_bytes().to_vec();
        pb_put_int32(&mut no_qty, 1, 15);
        pb_put_int32(&mut no_qty, 2, 1);
        pb_put_double(&mut no_qty, 3, 0.48);
        decode(&tick);
        assert!(
            matches!(decode(&no_qty).as_slice(),[Event::BookSnapshot{bids,..}] if bids.is_empty())
        );
    }
    #[test]
    fn tws_error_codes_317_1100_2110_1101_1102_invalidate_session_books_cleanly() {
        fn build_proto_error(id: i32, code: i32, msg: &str) -> Vec<u8> {
            let mut body = Vec::new();
            pb_put_int32(&mut body, 1, id);
            pb_put_int32(&mut body, 3, code);
            pb_put_str(&mut body, 4, msg);
            let mut frame = Vec::with_capacity(4 + body.len());
            frame.extend_from_slice(&(200 + 4u32).to_be_bytes());
            frame.extend_from_slice(&body);
            frame
        }

        let mut sess = IbkrSessionFold::new();
        let req = Request::ReqMktDepth {
            req_id: 700,
            contract: ContractSpec {
                con_id: Some(9001),
                symbol: Some("CPIY".to_owned()),
                sec_type: Some("OPT".to_owned()),
                last_trade_date_or_contract_month: Some("20261215".to_owned()),
                strike: Some("0.0".to_owned()),
                right: Some("C".to_owned()),
                multiplier: None,
                exchange: Some("FORECASTX".to_owned()),
                primary_exch: None,
                currency: Some("USD".to_owned()),
                local_symbol: Some("CPIY_121526_0.0_YES".to_owned()),
                trading_class: None,
                include_expired: false,
                combo_legs: Vec::new(),
            },
            num_rows: 5,
            is_smart_depth: false,
        }
        .to_v228_payload()
        .expect("encode reqMktDepth");
        sess.on_outbound(3, &req);

        // Code 317 MUST emit an empty full BookSnapshot clearing depth for req_id=700!
        let f317 = build_proto_error(700, 317, "Market depth data has been RESET");
        let e317 = sess
            .decode_inbound("tws/v228", "U30490765", 3, &f317)
            .expect("decode 317");
        assert!(matches!(
            e317.as_slice(),
            [Event::BookSnapshot {
                extent: BookExtent::Full,
                bids,
                asks,
                stream_id: 3,
                ..
            }] if bids.is_empty() && asks.is_empty()
        ));

        // Code 1100 and 2110 MUST emit Maintenance { active: true } retiring all IBKR books!
        for code in [1100, 2110] {
            let frame = build_proto_error(-1, code, "Connectivity lost");
            let evs = sess
                .decode_inbound("tws/v228", "U30490765", 3, &frame)
                .expect("decode disconnect");
            assert!(matches!(
                evs.as_slice(),
                [Event::Maintenance { origin, active: true }] if origin == "ibkr"
            ));
        }

        // Code 1101 and 1102 MUST clear Maintenance { active: false }!
        for code in [1101, 1102] {
            let frame = build_proto_error(-1, code, "Connectivity restored");
            let evs = sess
                .decode_inbound("tws/v228", "U30490765", 3, &frame)
                .expect("decode restore");
            assert!(matches!(
                evs.as_slice(),
                [Event::Maintenance { origin, active: false }] if origin == "ibkr"
            ));
        }
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
view::encoded_choice!(MarketDataType {
    0 => Live,
    1 => Frozen,
    2 => Delayed,
    3 => DelayedFrozen,
});
view::encoded_record!(ComboLegSpec { con_id, ratio, action, exchange, open_close });
view::encoded_record!(ContractSpec { con_id, symbol, sec_type, last_trade_date_or_contract_month, strike, right, multiplier, exchange, primary_exch, currency, local_symbol, trading_class, include_expired, combo_legs });
view::encoded_choice!(OrderAction {
    0 => Buy,
    1 => Sell,
});
view::encoded_choice!(Request {
    0 => StartApi { client_id, optional_capabilities },
    1 => ReqMarketDataType { market_data_type },
    2 => ReqMktData { req_id, contract, generic_tick_list, snapshot },
    3 => CancelMktData { req_id },
    4 => ReqMktDepth { req_id, contract, num_rows, is_smart_depth },
    5 => CancelMktDepth { req_id, is_smart_depth },
    6 => ReqContractData { req_id, contract },
    7 => CancelContractData { req_id },
    8 => ReqSecDefOptParams { req_id, underlying_symbol, fut_fop_exchange, underlying_sec_type, underlying_con_id },
    9 => ReqCurrentTime,
    10 => ReqCurrentTimeInMillis,
    11 => ReqPositions,
    12 => CancelPositions,
    13 => ReqAccountSummary { req_id, group, tags },
    14 => CancelAccountSummary { req_id },
    15 => ReqAccountData { subscribe, acct_code },
    16 => ReqExecutions { req_id, acct_code, symbol, sec_type, exchange, last_n_days },
    17 => ReqConfig { req_id },
    18 => ReqOpenOrders,
    19 => ReqAllOpenOrders,
    20 => ReqCompletedOrders { api_only },
    21 => PlaceOrder { order_id, contract, action, order_type, total_quantity_decimal, limit_price_decimal, tif, account, order_ref, what_if },
    22 => CancelOrder { order_id },
});
view::encoded_record!(DepthSubState { listing_code, bids_by_pos, asks_by_pos, emitted_snapshot });
view::encoded_record!(TopSubState { reportable_requested, listing_code, live, bid_px, bid_sz, ask_px, ask_sz });
view::encoded_record!(IbkrSessionFold { reportable, retired_subscription, reports, depth_subs, top_subs, managed_accounts, order_accounts, exec_accounts });
