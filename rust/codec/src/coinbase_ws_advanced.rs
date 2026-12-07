//! Coinbase Advanced Trade WebSocket session grammar (`coinbase/advanced-trade/ws`).
//!
//! Endpoints:
//! - Public: `wss://advanced-trade-ws.coinbase.com`
//! - Private: `wss://advanced-trade-ws-user.coinbase.com`
//!
//! Enforces Coinbase's live-verified `< 50` per-session L2 product cap at `<= 25` products per
//! `level2` subscribe command and decodes every channel (including `"level2"` streaming back as
//! `"l2_data"`) with contiguous per-connection `sequence_num`.

use serde_json::{Map, Value};

use crate::json::parse_object;
use crate::{Refusal, SourceInstant, SubjectKey};

/// Grammar identifiers for Coinbase Advanced Trade WebSocket endpoints.
pub const GRAMMAR_PUBLIC: &str = "coinbase/advanced-trade/ws/public";
pub const GRAMMAR_USER: &str = "coinbase/advanced-trade/ws/user";

/// Safe per-session product cap on Coinbase `level2` (live probe failed at `n = 50`).
pub const MAX_LEVEL2_PRODUCTS_PER_SESSION: usize = 25;

/// Closed specification of a Coinbase Advanced Trade WebSocket channel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChannelSpec {
    Heartbeats,
    Ticker { product_ids: Vec<String> },
    TickerBatch { product_ids: Vec<String> },
    MarketTrades { product_ids: Vec<String> },
    Level2 { product_ids: Vec<String> },
    Status { product_ids: Vec<String> },
    Candles { product_ids: Vec<String> },
    User { product_ids: Vec<String> },
    FuturesBalanceSummary,
}

/// Outbound subscribe/unsubscribe command (JWT injected at `wire`'s credential boundary when required).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Subscribe { channel: ChannelSpec },
    Unsubscribe { channel: ChannelSpec },
}

fn validate_products(
    parameter: &'static str,
    products: &[String],
    max: Option<usize>,
) -> Result<Value, Refusal> {
    if products.is_empty() {
        return Err(Refusal::RequestBound {
            parameter,
            detail: "product_ids must contain at least one product".to_owned(),
        });
    }
    if let Some(limit) = max {
        if products.len() > limit {
            return Err(Refusal::RequestBound {
                parameter,
                detail: format!(
                    "contains {} products, exceeding per-session cap {limit}",
                    products.len()
                ),
            });
        }
    }
    Ok(Value::Array(
        products.iter().map(|s| Value::String(s.clone())).collect(),
    ))
}

impl Request {
    /// Encode to JSON bytes (pure wire grammar validation; pass operational plan quotas via
    /// [`Self::to_json_bytes_bounded`]).
    pub fn to_json_bytes(&self, jwt: Option<&str>) -> Result<Vec<u8>, Refusal> {
        self.to_json_bytes_bounded(jwt, None)
    }

    /// Encode to JSON bytes enforcing an optional data-driven `max_products` cap from the active
    /// plan / world specification.
    pub fn to_json_bytes_bounded(
        &self,
        jwt: Option<&str>,
        max_products: Option<usize>,
    ) -> Result<Vec<u8>, Refusal> {
        let (req_type, channel) = match self {
            Request::Subscribe { channel } => ("subscribe", channel),
            Request::Unsubscribe { channel } => ("unsubscribe", channel),
        };
        let mut root = Map::new();
        root.insert("type".to_owned(), Value::String(req_type.to_owned()));
        let (ch_name, needs_jwt) = match channel {
            ChannelSpec::Heartbeats => ("heartbeats", false),
            ChannelSpec::Ticker { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, max_products)?,
                );
                ("ticker", false)
            }
            ChannelSpec::TickerBatch { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, max_products)?,
                );
                ("ticker_batch", false)
            }
            ChannelSpec::MarketTrades { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, max_products)?,
                );
                ("market_trades", false)
            }
            ChannelSpec::Level2 { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, max_products)?,
                );
                ("level2", false)
            }
            ChannelSpec::Status { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, max_products)?,
                );
                ("status", false)
            }
            ChannelSpec::Candles { product_ids } => {
                root.insert(
                    "product_ids".to_owned(),
                    validate_products("product_ids", product_ids, None)?,
                );
                ("candles", false)
            }
            ChannelSpec::User { product_ids } => {
                if !product_ids.is_empty() {
                    root.insert(
                        "product_ids".to_owned(),
                        validate_products("product_ids", product_ids, None)?,
                    );
                }
                ("user", true)
            }
            ChannelSpec::FuturesBalanceSummary => ("futures_balance_summary", true),
        };
        root.insert("channel".to_owned(), Value::String(ch_name.to_owned()));
        if needs_jwt {
            let token = jwt.ok_or(Refusal::RequestBound {
                parameter: "jwt",
                detail: format!("private Coinbase channel `{ch_name}` requires a CDP JWT"),
            })?;
            if token.is_empty() {
                return Err(Refusal::RequestBound {
                    parameter: "jwt",
                    detail: "CDP JWT must not be empty".to_owned(),
                });
            }
            root.insert("jwt".to_owned(), Value::String(token.to_owned()));
        }
        serde_json::to_vec(&Value::Object(root)).map_err(|err| Refusal::BadFraming {
            part: "coinbase_ws_advanced::Request",
            detail: err.to_string(),
        })
    }
}

/// Closed event update mode on Coinbase channels (`snapshot` vs `update`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EventKind {
    Snapshot,
    Update,
}

impl EventKind {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "snapshot" => Ok(EventKind::Snapshot),
            "update" => Ok(EventKind::Update),
            other => Err(Refusal::UnknownVariant {
                field: "events[].type",
                value: other.to_owned(),
            }),
        }
    }
}

/// Closed message kind enumeration for Coinbase Advanced Trade WebSocket frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MessageKind {
    Subscriptions {
        channels: Vec<String>,
    },
    Heartbeats {
        heartbeat_counter: Option<u64>,
    },
    L2Data {
        event_kind: Option<EventKind>,
        update_count: usize,
    },
    MarketTrades {
        event_kind: Option<EventKind>,
        trade_count: usize,
    },
    Ticker {
        event_kind: Option<EventKind>,
    },
    TickerBatch {
        event_kind: Option<EventKind>,
    },
    Status {
        event_kind: Option<EventKind>,
    },
    Candles {
        event_kind: Option<EventKind>,
    },
    User,
    FuturesBalanceSummary,
    Error {
        message: String,
    },
}

/// Decoded wire projection of one Coinbase Advanced Trade WebSocket frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    pub kind: MessageKind,
    /// Monotonic per-connection sequence number starting at `0` (`None` on `type: "error"`).
    pub sequence_num: Option<u64>,
    /// Envelope RFC3339 nanosecond UTC timestamp when carried.
    pub source_instant: Option<SourceInstant>,
    pub subject_keys: Vec<SubjectKey>,
}

/// Strictly decode one Coinbase Advanced Trade WebSocket JSON frame.
pub fn decode(bytes: &[u8]) -> Result<Projection, Refusal> {
    let root = parse_object(bytes)?;

    if let Some("error") = root.opt_nonempty_str("type")? {
        let message = root.req_str("message")?.to_owned();
        return Ok(Projection {
            kind: MessageKind::Error { message },
            sequence_num: None,
            source_instant: None,
            subject_keys: Vec::new(),
        });
    }

    let channel = root.req_str("channel")?;
    let sequence_num = Some(root.req_u64("sequence_num")?);
    let source_instant = root
        .opt_nonempty_str("timestamp")?
        .map(|s| SourceInstant::Rfc3339(s.to_owned()));
    let events = root.req_array("events")?;
    let mut subject_keys = Vec::new();

    let kind = match channel {
        "subscriptions" => {
            let mut channels = Vec::new();
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(subs) = ev.opt_obj("subscriptions")? {
                    for k in subs.keys() {
                        channels.push(k.to_owned());
                    }
                }
            }
            MessageKind::Subscriptions { channels }
        }
        "heartbeats" => {
            let mut counter = None;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(c) = ev.opt_u64("heartbeat_counter")? {
                    counter = Some(c);
                }
            }
            MessageKind::Heartbeats {
                heartbeat_counter: counter,
            }
        }
        "l2_data" => {
            let mut event_kind = None;
            let mut update_count = 0usize;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(t) = ev.opt_nonempty_str("type")? {
                    event_kind = Some(EventKind::parse(t)?);
                }
                if let Some(pid) = ev.opt_nonempty_str("product_id")? {
                    subject_keys.push(SubjectKey::new("coinbase.product_id", pid));
                }
                if let Some(updates) = ev.opt_array("updates")? {
                    update_count += updates.len();
                }
            }
            MessageKind::L2Data {
                event_kind,
                update_count,
            }
        }
        "market_trades" => {
            let mut event_kind = None;
            let mut trade_count = 0usize;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(t) = ev.opt_nonempty_str("type")? {
                    event_kind = Some(EventKind::parse(t)?);
                }
                if let Some(trades) = ev.opt_array("trades")? {
                    trade_count += trades.len();
                    for tr_val in trades {
                        let tr = tr_val.as_obj("events[].trades[]")?;
                        if let Some(pid) = tr.opt_nonempty_str("product_id")? {
                            let key = SubjectKey::new("coinbase.product_id", pid);
                            if !subject_keys.contains(&key) {
                                subject_keys.push(key);
                            }
                        }
                    }
                }
            }
            MessageKind::MarketTrades {
                event_kind,
                trade_count,
            }
        }
        "ticker" | "ticker_batch" => {
            let mut event_kind = None;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(t) = ev.opt_nonempty_str("type")? {
                    event_kind = Some(EventKind::parse(t)?);
                }
                if let Some(tickers) = ev.opt_array("tickers")? {
                    for tk_val in tickers {
                        let tk = tk_val.as_obj("events[].tickers[]")?;
                        if let Some(pid) = tk.opt_nonempty_str("product_id")? {
                            let key = SubjectKey::new("coinbase.product_id", pid);
                            if !subject_keys.contains(&key) {
                                subject_keys.push(key);
                            }
                        }
                    }
                }
            }
            if channel == "ticker" {
                MessageKind::Ticker { event_kind }
            } else {
                MessageKind::TickerBatch { event_kind }
            }
        }
        "status" => {
            let mut event_kind = None;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(t) = ev.opt_nonempty_str("type")? {
                    event_kind = Some(EventKind::parse(t)?);
                }
                if let Some(products) = ev.opt_array("products")? {
                    for p_val in products {
                        let p = p_val.as_obj("events[].products[]")?;
                        if let Some(id) = p.opt_nonempty_str("id")? {
                            subject_keys.push(SubjectKey::new("coinbase.product_id", id));
                        }
                    }
                }
            }
            MessageKind::Status { event_kind }
        }
        "candles" => {
            let mut event_kind = None;
            for item in events {
                let ev = item.as_obj("events[]")?;
                if let Some(t) = ev.opt_nonempty_str("type")? {
                    event_kind = Some(EventKind::parse(t)?);
                }
                if let Some(candles) = ev.opt_array("candles")? {
                    for c_val in candles {
                        let c = c_val.as_obj("events[].candles[]")?;
                        if let Some(pid) = c.opt_nonempty_str("product_id")? {
                            let key = SubjectKey::new("coinbase.product_id", pid);
                            if !subject_keys.contains(&key) {
                                subject_keys.push(key);
                            }
                        }
                    }
                }
            }
            MessageKind::Candles { event_kind }
        }
        "user" => MessageKind::User,
        "futures_balance_summary" => MessageKind::FuturesBalanceSummary,
        other => {
            return Err(Refusal::UnknownVariant {
                field: "channel",
                value: other.to_owned(),
            });
        }
    };

    Ok(Projection {
        kind,
        sequence_num,
        source_instant,
        subject_keys,
    })
}

/// Project one Coinbase Advanced Trade WS JSON frame into the canonical §2 [`exact::tree::Node`],
/// slicing Coinbase's RFC 3339 timestamps (`timestamp`, `events[*].trades[*].time`,
/// `events[*].updates[*].event_time`) into verbatim calendar field tokens (§3.3).
pub fn project_node(bytes: &[u8]) -> Result<crate::tree::Node, Refusal> {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
    const DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (&[SliceStep::Key(b"timestamp")], DateTimeGrammar::Rfc3339),
        (
            &[
                SliceStep::Key(b"events"),
                SliceStep::EachElement,
                SliceStep::Key(b"trades"),
                SliceStep::EachElement,
                SliceStep::Key(b"time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"events"),
                SliceStep::EachElement,
                SliceStep::Key(b"updates"),
                SliceStep::EachElement,
                SliceStep::Key(b"event_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
    ];
    let mut node = crate::tree::parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DT_PATHS)?;
    Ok(node)
}
