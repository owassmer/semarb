//! Kalshi Predictions WebSocket v2 JSON session grammar (`kalshi/trade-api/ws/v2`): the reader of
//! what Kalshi sends (`sid`, `seq`, subject keys, pull references, source instants, and control
//! acknowledgments and errors). What the desk sends is described by the rows compiled from
//! Kalshi's AsyncAPI document and written by [`crate::encode`].

use crate::json::{parse_object, JsonObject, JsonValue};
use crate::{PullReference, Refusal, SourceInstant, SubjectKey};

/// Grammar identifier matching Kalshi's WebSocket v2 endpoint path.
pub const GRAMMAR: &str = "kalshi/trade-api/ws/v2";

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
