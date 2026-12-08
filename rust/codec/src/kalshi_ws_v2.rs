//! Kalshi Predictions WebSocket v2 JSON session grammar (`kalshi/trade-api/ws/v2`).
//!
//! Endpoint: `wss://api.elections.kalshi.com/trade-api/ws/v2` (and `/trade-api/v2/external-feeds`).
//! Provides typed read/subscription request forms and wire projections (`sid`, `seq`, subject
//! keys, pull references, source instants, and control acknowledgments/errors).

use std::num::NonZeroU64;

use serde_json::{Map, Value};

use crate::json::{parse_object, JsonObject, JsonValue};
use crate::{PullReference, Refusal, SourceInstant, SubjectKey};

/// Grammar identifier matching Kalshi's WebSocket v2 endpoint path.
pub const GRAMMAR: &str = "kalshi/trade-api/ws/v2";

/// Documented maximum markets per `orderbook_delta` subscription (`orderbook-updates.md`).
pub const MAX_ORDERBOOK_MARKETS_PER_SUB: usize = 500_000;

/// Documented maximum `shard_factor` on `communications` (`communications.md`).
pub const MAX_SHARD_FACTOR: u16 = 100;

/// Conflation interval admitted by `orderbook_delta` (`orderbook-updates.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpdateIntervalMs {
    Ms0,
    Ms100,
    Ms1000,
}

impl UpdateIntervalMs {
    pub fn as_u64(self) -> u64 {
        match self {
            UpdateIntervalMs::Ms0 => 0,
            UpdateIntervalMs::Ms100 => 100,
            UpdateIntervalMs::Ms1000 => 1_000,
        }
    }
}

/// Validated server-side sharding parameters for Kalshi `communications`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Shard {
    factor: u16,
    key: u16,
}

impl Shard {
    pub fn new(factor: u16, key: u16) -> Result<Self, Refusal> {
        if factor == 0 {
            return Err(Refusal::RequestBound {
                parameter: "shard_factor",
                detail: "shard_factor must be >= 1".to_owned(),
            });
        }
        if key >= factor {
            return Err(Refusal::RequestBound {
                parameter: "shard_key",
                detail: format!("must be < shard_factor ({factor}), got {key}"),
            });
        }
        Ok(Shard { factor, key })
    }

    pub fn factor(self) -> u16 {
        self.factor
    }

    pub fn key(self) -> u16 {
        self.key
    }
}

/// Visibility filter on Kalshi `communications`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UserFilter {
    AllUsers,
    SelfOnly,
}

/// Index selection for `cfbenchmarks_value` and `cfbenchmarks_value_5hz`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IndexSelection {
    All,
    Specific(Vec<String>),
}

/// Build canonical channel bytes for Kalshi Predictions WebSocket (JSON or SBE) in the grammar's
/// declared parameter order: `use_yes_price` (when explicit on orderbook streams), then `key`
/// (public API key identifier on authenticated sessions).
pub fn canonical_channel_for(
    base: &str,
    use_yes_price: Option<bool>,
    key_id: Option<&str>,
) -> Result<String, Refusal> {
    let mut params: Vec<(&str, &str)> = Vec::new();
    if let Some(flag) = use_yes_price {
        params.push(("use_yes_price", if flag { "true" } else { "false" }));
    }
    if let Some(key) = key_id {
        params.push(("key", key));
    }
    crate::canonical_channel(base, &params)
}

/// Closed specification of a single Kalshi WS v2 channel subscription.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChannelSpec {
    OrderbookDelta {
        market_tickers: Vec<String>,
        update_interval_ms: UpdateIntervalMs,
        /// Explicit Kalshi `use_yes_price` subscribe parameter (`orderbook_responses.md`,
        /// `binary-data.md`). Always written on the wire so the `sent` record holds the capture
        /// to the channel's canonical `;use_yes_price=<bool>` declaration.
        use_yes_price: bool,
    },
    Trade {
        market_tickers: Option<Vec<String>>,
    },
    Ticker {
        market_tickers: Option<Vec<String>>,
        send_initial_snapshot: bool,
    },
    MarketLifecycleV2,
    MultivariateMarketLifecycle,
    CoverMarketLifecycle,
    Communications {
        shard: Option<Shard>,
        user_filter: UserFilter,
    },
    CfBenchmarksValue {
        indices: IndexSelection,
    },
    CfBenchmarksValue5Hz {
        indices: IndexSelection,
    },
    PythValue {
        underlying_tickers: Option<Vec<String>>,
    },
    Fill {
        market_tickers: Option<Vec<String>>,
    },
    UserOrders {
        market_tickers: Option<Vec<String>>,
    },
    MarketPositions {
        market_tickers: Option<Vec<String>>,
    },
    OrderGroupUpdates,
}

/// Action on an existing subscription (`update_subscription`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UpdateAction {
    AddMarkets { market_tickers: Vec<String> },
    DeleteMarkets { market_tickers: Vec<String> },
    GetSnapshot { market_tickers: Option<Vec<String>> },
    SubscribeIndices { indices: IndexSelection },
    UnsubscribeIndices { indices: IndexSelection },
    IndexList,
}

/// Outbound read/subscription command on Kalshi WS v2 (zero order constructors).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Subscribe {
        id: NonZeroU64,
        channel: ChannelSpec,
    },
    Unsubscribe {
        id: NonZeroU64,
        sids: Vec<u64>,
    },
    UpdateSubscription {
        id: NonZeroU64,
        sid: u64,
        action: UpdateAction,
    },
    ListSubscriptions {
        id: NonZeroU64,
    },
}

fn validate_nonempty_tickers(
    parameter: &'static str,
    tickers: &[String],
    max: Option<usize>,
) -> Result<(), Refusal> {
    if tickers.is_empty() {
        return Err(Refusal::RequestBound {
            parameter,
            detail: "must contain at least one ticker".to_owned(),
        });
    }
    if let Some(limit) = max {
        if tickers.len() > limit {
            return Err(Refusal::RequestBound {
                parameter,
                detail: format!(
                    "contains {} tickers, exceeding configured limit {limit}",
                    tickers.len()
                ),
            });
        }
    }
    Ok(())
}

fn strings_to_json_array(items: &[String]) -> Value {
    Value::Array(items.iter().map(|s| Value::String(s.clone())).collect())
}

fn indices_to_json_array(indices: &IndexSelection) -> Result<Value, Refusal> {
    match indices {
        IndexSelection::All => Ok(Value::Array(vec![Value::String("all".to_owned())])),
        IndexSelection::Specific(list) => {
            if list.is_empty() {
                return Err(Refusal::RequestBound {
                    parameter: "index_ids",
                    detail: "specific index_ids list must not be empty".to_owned(),
                });
            }
            Ok(strings_to_json_array(list))
        }
    }
}

impl Request {
    /// Encode this typed command to canonical JSON UTF-8 bytes (pure wire grammar validation;
    /// pass operational plan quotas via [`Self::to_json_bytes_bounded`]).
    pub fn to_json_bytes(&self) -> Result<Vec<u8>, Refusal> {
        self.to_json_bytes_bounded(None)
    }

    /// Encode this typed command to canonical JSON UTF-8 bytes enforcing an optional data-driven
    /// operational `max_subjects` cap from the active plan / world specification.
    pub fn to_json_bytes_bounded(&self, max_subjects: Option<usize>) -> Result<Vec<u8>, Refusal> {
        let mut root = Map::new();
        match self {
            Request::Subscribe { id, channel } => {
                root.insert("id".to_owned(), Value::from(id.get()));
                root.insert("cmd".to_owned(), Value::String("subscribe".to_owned()));
                let mut params = Map::new();
                let ch_name = match channel {
                    ChannelSpec::OrderbookDelta {
                        market_tickers,
                        update_interval_ms,
                        use_yes_price,
                    } => {
                        validate_nonempty_tickers("market_tickers", market_tickers, max_subjects)?;
                        params.insert(
                            "market_tickers".to_owned(),
                            strings_to_json_array(market_tickers),
                        );
                        params.insert(
                            "update_interval_ms".to_owned(),
                            Value::from(update_interval_ms.as_u64()),
                        );
                        params.insert("use_yes_price".to_owned(), Value::Bool(*use_yes_price));
                        "orderbook_delta"
                    }
                    ChannelSpec::Trade { market_tickers } => {
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                        "trade"
                    }
                    ChannelSpec::Ticker {
                        market_tickers,
                        send_initial_snapshot,
                    } => {
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                        if *send_initial_snapshot {
                            params.insert("send_initial_snapshot".to_owned(), Value::Bool(true));
                        }
                        "ticker"
                    }
                    ChannelSpec::MarketLifecycleV2 => "market_lifecycle_v2",
                    ChannelSpec::MultivariateMarketLifecycle => "multivariate_market_lifecycle",
                    ChannelSpec::CoverMarketLifecycle => "cover_market_lifecycle",
                    ChannelSpec::Communications { shard, user_filter } => {
                        if let Some(sh) = shard {
                            params.insert("shard_factor".to_owned(), Value::from(sh.factor()));
                            params.insert("shard_key".to_owned(), Value::from(sh.key()));
                        }
                        match user_filter {
                            UserFilter::AllUsers => {}
                            UserFilter::SelfOnly => {
                                params.insert(
                                    "user_filter".to_owned(),
                                    Value::String("self".to_owned()),
                                );
                            }
                        }
                        "communications"
                    }
                    ChannelSpec::CfBenchmarksValue { indices } => {
                        params.insert("index_ids".to_owned(), indices_to_json_array(indices)?);
                        "cfbenchmarks_value"
                    }
                    ChannelSpec::CfBenchmarksValue5Hz { indices } => {
                        params.insert("index_ids".to_owned(), indices_to_json_array(indices)?);
                        "cfbenchmarks_value_5hz"
                    }
                    ChannelSpec::PythValue { underlying_tickers } => {
                        if let Some(list) = underlying_tickers {
                            params.insert(
                                "underlying_tickers".to_owned(),
                                strings_to_json_array(list),
                            );
                        }
                        "pyth_value"
                    }
                    ChannelSpec::Fill { market_tickers } => {
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                        "fill"
                    }
                    ChannelSpec::UserOrders { market_tickers } => {
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                        "user_orders"
                    }
                    ChannelSpec::MarketPositions { market_tickers } => {
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                        "market_positions"
                    }
                    ChannelSpec::OrderGroupUpdates => "order_group_updates",
                };
                params.insert(
                    "channels".to_owned(),
                    Value::Array(vec![Value::String(ch_name.to_owned())]),
                );
                root.insert("params".to_owned(), Value::Object(params));
            }
            Request::Unsubscribe { id, sids } => {
                if sids.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "sids",
                        detail: "unsubscribe requires at least one sid".to_owned(),
                    });
                }
                root.insert("id".to_owned(), Value::from(id.get()));
                root.insert("cmd".to_owned(), Value::String("unsubscribe".to_owned()));
                let mut params = Map::new();
                params.insert(
                    "sids".to_owned(),
                    Value::Array(sids.iter().copied().map(Value::from).collect()),
                );
                root.insert("params".to_owned(), Value::Object(params));
            }
            Request::UpdateSubscription { id, sid, action } => {
                root.insert("id".to_owned(), Value::from(id.get()));
                root.insert(
                    "cmd".to_owned(),
                    Value::String("update_subscription".to_owned()),
                );
                let mut params = Map::new();
                params.insert("sid".to_owned(), Value::from(*sid));
                match action {
                    UpdateAction::AddMarkets { market_tickers } => {
                        validate_nonempty_tickers("market_tickers", market_tickers, max_subjects)?;
                        params.insert("action".to_owned(), Value::String("add_markets".to_owned()));
                        params.insert(
                            "market_tickers".to_owned(),
                            strings_to_json_array(market_tickers),
                        );
                    }
                    UpdateAction::DeleteMarkets { market_tickers } => {
                        validate_nonempty_tickers("market_tickers", market_tickers, max_subjects)?;
                        params.insert(
                            "action".to_owned(),
                            Value::String("delete_markets".to_owned()),
                        );
                        params.insert(
                            "market_tickers".to_owned(),
                            strings_to_json_array(market_tickers),
                        );
                    }
                    UpdateAction::GetSnapshot { market_tickers } => {
                        params.insert(
                            "action".to_owned(),
                            Value::String("get_snapshot".to_owned()),
                        );
                        if let Some(list) = market_tickers {
                            validate_nonempty_tickers("market_tickers", list, max_subjects)?;
                            params.insert("market_tickers".to_owned(), strings_to_json_array(list));
                        }
                    }
                    UpdateAction::SubscribeIndices { indices } => {
                        params.insert(
                            "action".to_owned(),
                            Value::String("subscribe_indices".to_owned()),
                        );
                        params.insert("index_ids".to_owned(), indices_to_json_array(indices)?);
                    }
                    UpdateAction::UnsubscribeIndices { indices } => {
                        params.insert(
                            "action".to_owned(),
                            Value::String("unsubscribe_indices".to_owned()),
                        );
                        params.insert("index_ids".to_owned(), indices_to_json_array(indices)?);
                    }
                    UpdateAction::IndexList => {
                        params.insert("action".to_owned(), Value::String("indexlist".to_owned()));
                    }
                }
                root.insert("params".to_owned(), Value::Object(params));
            }
            Request::ListSubscriptions { id } => {
                root.insert("id".to_owned(), Value::from(id.get()));
                root.insert(
                    "cmd".to_owned(),
                    Value::String("list_subscriptions".to_owned()),
                );
            }
        }
        serde_json::to_vec(&Value::Object(root)).map_err(|err| Refusal::BadFraming {
            part: "kalshi_ws_v2::Request",
            detail: err.to_string(),
        })
    }
}

/// Closed lifecycle event_type enumeration across Kalshi lifecycle channels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LifecycleEventType {
    Created,
    Activated,
    Deactivated,
    CloseDateUpdated,
    Determined,
    Settled,
    MetadataUpdated,
}

impl LifecycleEventType {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "created" => Ok(LifecycleEventType::Created),
            "activated" => Ok(LifecycleEventType::Activated),
            "deactivated" => Ok(LifecycleEventType::Deactivated),
            "close_date_updated" => Ok(LifecycleEventType::CloseDateUpdated),
            "determined" => Ok(LifecycleEventType::Determined),
            "settled" => Ok(LifecycleEventType::Settled),
            "metadata_updated" => Ok(LifecycleEventType::MetadataUpdated),
            other => Err(Refusal::UnknownVariant {
                field: "msg.event_type",
                value: other.to_owned(),
            }),
        }
    }
}

/// Closed message kind enumeration for Kalshi WS v2 JSON frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MessageKind {
    Subscribed {
        cmd_id: Option<u64>,
        channel: String,
    },
    Unsubscribed {
        cmd_id: Option<u64>,
    },
    Ok {
        cmd_id: Option<u64>,
    },
    ListSubscriptions {
        cmd_id: Option<u64>,
    },
    Error {
        cmd_id: Option<u64>,
        code: Option<i64>,
        message: Option<String>,
    },
    OrderbookSnapshot {
        clock: Option<u64>,
    },
    OrderbookDelta {
        clock: Option<u64>,
    },
    Trade {
        trade_id: Option<String>,
    },
    Ticker,
    MarketLifecycleV2 {
        event_type: LifecycleEventType,
    },
    MultivariateMarketLifecycle {
        event_type: LifecycleEventType,
    },
    CoverMarketLifecycle {
        event_type: LifecycleEventType,
    },
    EventLifecycle,
    MilestoneUpdated {
        milestone_id: Option<String>,
    },
    CfBenchmarksValue {
        index_id: String,
    },
    CfBenchmarksValue5Hz {
        index_id: String,
    },
    PythValue {
        symbol: Option<String>,
    },
    RfqCreated {
        rfq_id: String,
        rfq_batch_id: Option<String>,
    },
    RfqDeleted {
        rfq_id: String,
        rfq_batch_id: Option<String>,
    },
    RfqBatchCreated {
        rfq_batch_id: Option<String>,
    },
    RfqBatchDeleted {
        rfq_batch_id: Option<String>,
    },
    QuoteCreated {
        quote_id: Option<String>,
    },
    QuoteAccepted {
        quote_id: Option<String>,
    },
    QuoteExecuted {
        quote_id: Option<String>,
    },
    QuoteDeleted {
        quote_id: Option<String>,
    },
    Fill {
        trade_id: Option<String>,
    },
    UserOrder {
        order_id: Option<String>,
    },
    MarketPosition,
    OrderGroupUpdates,
}

/// Decoded wire projection of one Kalshi WS v2 JSON frame (zero semantic assertions).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    pub kind: MessageKind,
    /// Server-assigned subscription ID when carried on the frame.
    pub sid: Option<u64>,
    /// Per-subscription monotonic sequence number when carried (`None` on `ticker` and controls).
    pub seq: Option<u64>,
    /// Envelope `sending_ts_ms` (Unix ms) when carried.
    pub sending_ts_ms: Option<i64>,
    /// Primary source instant carried inside the message payload, with explicit clock unit.
    pub source_instant: Option<SourceInstant>,
    /// Opaque subject keys named by this frame.
    pub subject_keys: Vec<SubjectKey>,
    /// Explicit pull references stated by this frame.
    pub pull_references: Vec<PullReference>,
}

fn push_opt_market(keys: &mut Vec<SubjectKey>, msg: &JsonObject) -> Result<(), Refusal> {
    if let Some(ticker) = msg.opt_nonempty_str("market_ticker")? {
        keys.push(SubjectKey::new("kalshi.market_ticker", ticker));
    }
    Ok(())
}

fn extract_mve_leg_refs(refs: &mut Vec<PullReference>, msg: &JsonObject) -> Result<(), Refusal> {
    if let Some(legs) = msg.opt_array("mve_selected_legs")? {
        for item in legs {
            let leg = item.as_obj("msg.mve_selected_legs[]")?;
            if let Some(mt) = leg.opt_nonempty_str("market_ticker")? {
                refs.push(PullReference::new(
                    "mve_selected_leg_market",
                    "kalshi.market_ticker",
                    mt,
                ));
            }
            if let Some(et) = leg.opt_nonempty_str("event_ticker")? {
                refs.push(PullReference::new(
                    "mve_selected_leg_event",
                    "kalshi.event_ticker",
                    et,
                ));
            }
        }
    }
    Ok(())
}

fn extract_lifecycle_fields(
    msg: &JsonObject,
    keys: &mut Vec<SubjectKey>,
    refs: &mut Vec<PullReference>,
) -> Result<(LifecycleEventType, Option<SourceInstant>), Refusal> {
    let event_type = LifecycleEventType::parse(msg.req_str("event_type")?)?;
    push_opt_market(keys, msg)?;
    if let Some(meta) = msg.opt_obj("additional_metadata")? {
        if let Some(et) = meta.opt_nonempty_str("event_ticker")? {
            refs.push(PullReference::new(
                "market_event",
                "kalshi.event_ticker",
                et,
            ));
        }
    }
    if let Some(et) = msg.opt_nonempty_str("event_ticker")? {
        refs.push(PullReference::new(
            "market_event",
            "kalshi.event_ticker",
            et,
        ));
    }
    let instant = match event_type {
        LifecycleEventType::Determined => msg
            .opt_i64("determination_ts")?
            .map(SourceInstant::UnixSeconds),
        LifecycleEventType::Settled => msg.opt_i64("settled_ts")?.map(SourceInstant::UnixSeconds),
        LifecycleEventType::CloseDateUpdated => {
            msg.opt_i64("close_ts")?.map(SourceInstant::UnixSeconds)
        }
        LifecycleEventType::Created => msg.opt_i64("open_ts")?.map(SourceInstant::UnixSeconds),
        LifecycleEventType::Activated
        | LifecycleEventType::Deactivated
        | LifecycleEventType::MetadataUpdated => None,
    };
    Ok((event_type, instant))
}

fn extract_cfb_source_instant(msg: &JsonObject) -> Result<Option<SourceInstant>, Refusal> {
    if let Some(ts_ms) = msg.opt_i64("source_ts_ms")? {
        return Ok(Some(SourceInstant::UnixMillis(ts_ms)));
    }
    if let Some(data_str) = msg.opt_nonempty_str("data")? {
        let inner = parse_object(data_str.as_bytes())?;
        if let Some(t) = inner.opt_i64("time")? {
            return Ok(Some(SourceInstant::UnixMillis(t)));
        }
    }
    if let Some(recv_ms) = msg.opt_i64("received_at")? {
        return Ok(Some(SourceInstant::UnixMillis(recv_ms)));
    }
    Ok(None)
}

/// Strictly decode one Kalshi WS v2 JSON text frame into its wire projection.
pub fn decode(bytes: &[u8]) -> Result<Projection, Refusal> {
    let root = parse_object(bytes)?;
    let msg_type = root.req_str("type")?;
    let cmd_id = root.opt_u64("id")?;
    let mut sid = root.opt_u64("sid")?;
    let seq = root.opt_u64("seq")?;
    let sending_ts_ms = root.opt_i64("sending_ts_ms")?;

    let mut subject_keys = Vec::new();
    let mut pull_references = Vec::new();
    let mut source_instant = None;

    let kind = match msg_type {
        "subscribed" => {
            let msg = root.req_obj("msg")?;
            let channel = msg.req_str("channel")?.to_owned();
            let sub_sid = msg.req_u64("sid")?;
            sid = Some(sub_sid);
            MessageKind::Subscribed { cmd_id, channel }
        }
        "unsubscribed" => MessageKind::Unsubscribed { cmd_id },
        "ok" => MessageKind::Ok { cmd_id },
        "list_subscriptions" => MessageKind::ListSubscriptions { cmd_id },
        "error" => {
            let (code, message) = match root.opt_obj("msg")? {
                Some(msg) => (msg.opt_i64("code")?, msg.opt_str("msg")?.map(str::to_owned)),
                None => (None, None),
            };
            MessageKind::Error {
                cmd_id,
                code,
                message,
            }
        }
        "orderbook_snapshot" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let clock = msg.opt_u64("clock")?;
            source_instant = clock.map(SourceInstant::ExchangeClock);
            MessageKind::OrderbookSnapshot { clock }
        }
        "orderbook_delta" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let clock = msg.opt_u64("clock")?;
            source_instant = match msg.opt_i64("ts_ms")? {
                Some(ms) => Some(SourceInstant::UnixMillis(ms)),
                None => clock.map(SourceInstant::ExchangeClock),
            };
            MessageKind::OrderbookDelta { clock }
        }
        "trade" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let trade_id = msg.opt_nonempty_str("trade_id")?.map(str::to_owned);
            source_instant = match msg.opt_i64("ts_ms")? {
                Some(ms) => Some(SourceInstant::UnixMillis(ms)),
                None => msg.opt_i64("ts")?.map(SourceInstant::UnixSeconds),
            };
            MessageKind::Trade { trade_id }
        }
        "ticker" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            source_instant = match msg.opt_i64("ts_ms")? {
                Some(ms) => Some(SourceInstant::UnixMillis(ms)),
                None => msg.opt_i64("ts")?.map(SourceInstant::UnixSeconds),
            };
            MessageKind::Ticker
        }
        "market_lifecycle_v2" => {
            let msg = root.req_obj("msg")?;
            let (event_type, instant) =
                extract_lifecycle_fields(msg, &mut subject_keys, &mut pull_references)?;
            source_instant = instant;
            MessageKind::MarketLifecycleV2 { event_type }
        }
        "multivariate_market_lifecycle" => {
            let msg = root.req_obj("msg")?;
            let (event_type, instant) =
                extract_lifecycle_fields(msg, &mut subject_keys, &mut pull_references)?;
            source_instant = instant;
            MessageKind::MultivariateMarketLifecycle { event_type }
        }
        "cover_market_lifecycle" => {
            let msg = root.req_obj("msg")?;
            let (event_type, instant) =
                extract_lifecycle_fields(msg, &mut subject_keys, &mut pull_references)?;
            source_instant = instant;
            MessageKind::CoverMarketLifecycle { event_type }
        }
        "event_lifecycle" => {
            let msg = root.req_obj("msg")?;
            if let Some(et) = msg.opt_nonempty_str("event_ticker")? {
                subject_keys.push(SubjectKey::new("kalshi.event_ticker", et));
            }
            if let Some(st) = msg.opt_nonempty_str("series_ticker")? {
                pull_references.push(PullReference::new(
                    "event_series",
                    "kalshi.series_ticker",
                    st,
                ));
            }
            MessageKind::EventLifecycle
        }
        "milestone_updated" => {
            let msg = root.req_obj("msg")?;
            source_instant = msg
                .opt_i64("last_updated_ts_us")?
                .map(SourceInstant::UnixMicros);
            let milestone_id = match msg.opt_obj("milestone")? {
                Some(m) => {
                    if let Some(related) = m.opt_array("related_event_tickers")? {
                        for item in related {
                            let et = item.as_str("msg.milestone.related_event_tickers[]")?;
                            if !et.is_empty() {
                                pull_references.push(PullReference::new(
                                    "milestone_related_event",
                                    "kalshi.event_ticker",
                                    et,
                                ));
                            }
                        }
                    }
                    let id = m.opt_nonempty_str("id")?.map(str::to_owned);
                    if let Some(ref mid) = id {
                        subject_keys.push(SubjectKey::new("kalshi.milestone_id", mid.clone()));
                    }
                    id
                }
                None => None,
            };
            MessageKind::MilestoneUpdated { milestone_id }
        }
        "cfbenchmarks_value" => {
            let msg = root.req_obj("msg")?;
            let index_id = msg.req_str("index_id")?.to_owned();
            subject_keys.push(SubjectKey::new("cfbenchmarks.index_id", index_id.clone()));
            source_instant = extract_cfb_source_instant(msg)?;
            MessageKind::CfBenchmarksValue { index_id }
        }
        "cfbenchmarks_value_5hz" => {
            let msg = root.req_obj("msg")?;
            let index_id = msg.req_str("index_id")?.to_owned();
            subject_keys.push(SubjectKey::new("cfbenchmarks.index_id", index_id.clone()));
            source_instant = extract_cfb_source_instant(msg)?;
            MessageKind::CfBenchmarksValue5Hz { index_id }
        }
        "pyth_value" => {
            let msg = root.req_obj("msg")?;
            let symbol = msg.opt_nonempty_str("symbol")?.map(str::to_owned);
            if let Some(ref sym) = symbol {
                subject_keys.push(SubjectKey::new("pyth.symbol", sym.clone()));
            }
            source_instant = msg.opt_i64("source_ts_ms")?.map(SourceInstant::UnixMillis);
            MessageKind::PythValue { symbol }
        }
        "rfq_created" => {
            let msg = root.req_obj("msg")?;
            let rfq_id = msg.req_str("id")?.to_owned();
            subject_keys.push(SubjectKey::new("kalshi.rfq_id", rfq_id.clone()));
            push_opt_market(&mut subject_keys, msg)?;
            if let Some(et) = msg.opt_nonempty_str("event_ticker")? {
                pull_references.push(PullReference::new("rfq_event", "kalshi.event_ticker", et));
            }
            if let Some(ct) = msg.opt_nonempty_str("mve_collection_ticker")? {
                pull_references.push(PullReference::new(
                    "mve_collection",
                    "kalshi.mve_collection_ticker",
                    ct,
                ));
            }
            extract_mve_leg_refs(&mut pull_references, msg)?;
            source_instant = msg
                .opt_nonempty_str("created_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            let rfq_batch_id = msg.opt_nonempty_str("rfq_batch_id")?.map(str::to_owned);
            MessageKind::RfqCreated {
                rfq_id,
                rfq_batch_id,
            }
        }
        "rfq_deleted" => {
            let msg = root.req_obj("msg")?;
            let rfq_id = msg.req_str("id")?.to_owned();
            subject_keys.push(SubjectKey::new("kalshi.rfq_id", rfq_id.clone()));
            push_opt_market(&mut subject_keys, msg)?;
            if let Some(et) = msg.opt_nonempty_str("event_ticker")? {
                pull_references.push(PullReference::new("rfq_event", "kalshi.event_ticker", et));
            }
            source_instant = msg
                .opt_nonempty_str("deleted_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            let rfq_batch_id = msg.opt_nonempty_str("rfq_batch_id")?.map(str::to_owned);
            MessageKind::RfqDeleted {
                rfq_id,
                rfq_batch_id,
            }
        }
        "rfq_batch_created" => {
            let msg = root.req_obj("msg")?;
            let rfq_batch_id = msg.opt_nonempty_str("rfq_batch_id")?.map(str::to_owned);
            if let Some(ref bid) = rfq_batch_id {
                subject_keys.push(SubjectKey::new("kalshi.rfq_batch_id", bid.clone()));
            }
            source_instant = msg
                .opt_nonempty_str("created_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::RfqBatchCreated { rfq_batch_id }
        }
        "rfq_batch_deleted" => {
            let msg = root.req_obj("msg")?;
            let rfq_batch_id = msg.opt_nonempty_str("rfq_batch_id")?.map(str::to_owned);
            if let Some(ref bid) = rfq_batch_id {
                subject_keys.push(SubjectKey::new("kalshi.rfq_batch_id", bid.clone()));
            }
            source_instant = msg
                .opt_nonempty_str("deleted_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::RfqBatchDeleted { rfq_batch_id }
        }
        "quote_created" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let quote_id = msg.opt_nonempty_str("quote_id")?.map(str::to_owned);
            source_instant = msg
                .opt_nonempty_str("created_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::QuoteCreated { quote_id }
        }
        "quote_accepted" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let quote_id = msg.opt_nonempty_str("quote_id")?.map(str::to_owned);
            source_instant = msg
                .opt_nonempty_str("accepted_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::QuoteAccepted { quote_id }
        }
        "quote_executed" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let quote_id = msg.opt_nonempty_str("quote_id")?.map(str::to_owned);
            source_instant = msg
                .opt_nonempty_str("executed_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::QuoteExecuted { quote_id }
        }
        "quote_deleted" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let quote_id = msg.opt_nonempty_str("quote_id")?.map(str::to_owned);
            source_instant = msg
                .opt_nonempty_str("deleted_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::QuoteDeleted { quote_id }
        }
        "fill" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let trade_id = msg.opt_nonempty_str("trade_id")?.map(str::to_owned);
            source_instant = msg.opt_i64("ts")?.map(SourceInstant::UnixSeconds);
            MessageKind::Fill { trade_id }
        }
        "user_order" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            let order_id = msg.opt_nonempty_str("order_id")?.map(str::to_owned);
            source_instant = msg
                .opt_nonempty_str("updated_ts")?
                .map(|s| SourceInstant::Rfc3339(s.to_owned()));
            MessageKind::UserOrder { order_id }
        }
        "market_position" => {
            let msg = root.req_obj("msg")?;
            push_opt_market(&mut subject_keys, msg)?;
            MessageKind::MarketPosition
        }
        "order_group_updates" => {
            let msg = root.req_obj("msg")?;
            if let Some(gid) = msg.opt_nonempty_str("order_group_id")? {
                subject_keys.push(SubjectKey::new("kalshi.order_group_id", gid));
            }
            MessageKind::OrderGroupUpdates
        }
        other => {
            return Err(Refusal::UnknownVariant {
                field: "type",
                value: other.to_owned(),
            });
        }
    };

    Ok(Projection {
        kind,
        sid,
        seq,
        sending_ts_ms,
        source_instant,
        subject_keys,
        pull_references,
    })
}

/// Extract the exact `index_id` strings from a `kalshi` `ok` response to `indexlist` if present.
pub fn extract_index_list(bytes: &[u8]) -> Result<Vec<String>, Refusal> {
    let root = parse_object(bytes)?;
    let msg = root.req_obj("msg")?;
    let arr = match msg.opt_array("index_ids")? {
        Some(a) => a,
        None => msg.req_array("indices")?,
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        match item {
            JsonValue::String(s) => out.push(s.clone()),
            JsonValue::Null
            | JsonValue::Bool(_)
            | JsonValue::Number(_)
            | JsonValue::Array(_)
            | JsonValue::Object(_) => {
                return Err(Refusal::BadFieldType {
                    field: "msg.index_ids[]",
                    expected: "string",
                });
            }
        }
    }
    Ok(out)
}

/// Project one Kalshi WS v2 JSON frame into the canonical §2 [`exact::tree::Node`]:
/// - Parses embedded JSON text inside `msg.data` on `cfbenchmarks_value` and
///   `cfbenchmarks_value_5hz` (grammar-level nested encoding).
/// - Slices Kalshi's RFC 3339 timestamps (`msg.ts` when text, `msg.time`, `msg.created_ts`,
///   `msg.deleted_ts`, `msg.created_time`, `msg.last_update_time`, `msg.expiration_time`,
///   `msg.updated_ts`, and milestone dates) into verbatim calendar field tokens (§3.3).
pub fn project_node(bytes: &[u8]) -> Result<crate::tree::Node, Refusal> {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, Node, SliceStep};
    const DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"ts")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"time")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"created_ts")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"deleted_ts")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"created_time")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"last_update_time")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"expiration_time")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[SliceStep::Key(b"msg"), SliceStep::Key(b"updated_ts")],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"msg"),
                SliceStep::Key(b"milestone"),
                SliceStep::Key(b"last_updated_ts"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"msg"),
                SliceStep::Key(b"milestone"),
                SliceStep::Key(b"start_date"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"msg"),
                SliceStep::Key(b"milestone"),
                SliceStep::Key(b"end_date"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"msg"),
                SliceStep::Key(b"milestone"),
                SliceStep::Key(b"details"),
                SliceStep::Key(b"away_last_games"),
                SliceStep::EachElement,
                SliceStep::Key(b"date"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"msg"),
                SliceStep::Key(b"milestone"),
                SliceStep::Key(b"details"),
                SliceStep::Key(b"home_last_games"),
                SliceStep::EachElement,
                SliceStep::Key(b"date"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
    ];
    let mut node = crate::tree::parse_json_node(bytes)?;
    // Grammar-level nested JSON slicing: on `cfbenchmarks_value` / `cfbenchmarks_value_5hz`,
    // `msg.data` carries an embedded UTF-8 JSON object string.
    if let Node::Object { members } = &mut node {
        let is_cfb = members.iter().any(|m| {
            m.key.is(b"type")
                && matches!(
                    &m.value,
                    Node::Text { bytes }
                        if bytes.is(b"cfbenchmarks_value") || bytes.is(b"cfbenchmarks_value_5hz")
                )
        });
        if is_cfb {
            let msg_count = members.iter().filter(|m| m.key.is(b"msg")).count();
            if msg_count == 1 {
                for m in members.iter_mut() {
                    if m.key.is(b"msg") {
                        if let Node::Object {
                            members: msg_members,
                        } = &mut m.value
                        {
                            let data_count =
                                msg_members.iter().filter(|mm| mm.key.is(b"data")).count();
                            if data_count == 1 {
                                for mm in msg_members.iter_mut() {
                                    if mm.key.is(b"data") {
                                        if let Node::Text { bytes: inner } = &mm.value {
                                            mm.value = crate::tree::parse_json_node(inner.bytes())?;
                                        }
                                        break;
                                    }
                                }
                            }
                        }
                        break;
                    }
                }
            }
        }
    }
    slice_datetime_fields(&mut node, DT_PATHS)?;
    Ok(node)
}
