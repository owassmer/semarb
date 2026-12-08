//! Kalshi Trade API v2 REST session grammar (`kalshi/trade-api/v2`).
//!
//! ONE unified [`Request`] enum covering every operation the Kalshi v2 REST protocol admits
//! (catalog reads, authenticated portfolio read-backs, V2 order create/cancel/amend on
//! `/trade-api/v2/portfolio/events/orders*`, and RFQ quotes on `/trade-api/v2/communications/quotes*`),
//! all encoding to [`EncodedHttpRequest`] carrying its closed [`NormalizedOperationKind`].

use crate::json::{parse_object, JsonObject};
use crate::tree::{parse_json_node, validate_exact_decimal, Node};
use crate::{
    encode_query, percent_encode, EncodedHttpRequest, NormalizedOperationKind, PullReference,
    Refusal, SubjectKey,
};

/// Grammar identifier and default host.
pub const GRAMMAR: &str = "kalshi/trade-api/v2";
pub const HOST: &str = "api.elections.kalshi.com";

/// Documented maximum markets per `GET /trade-api/v2/markets` page.
pub const MAX_MARKETS_LIMIT: u16 = 1_000;
/// Documented maximum tickers per `GET /trade-api/v2/markets?tickers=...` batch call.
pub const MAX_MARKETS_TICKERS_BATCH: usize = 100;
/// Documented maximum events per `GET /trade-api/v2/events` page.
pub const MAX_EVENTS_LIMIT: u16 = 200;

/// Market status filter for `GET /trade-api/v2/markets` and `/events`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StatusFilter {
    Unopened,
    Open,
    Closed,
    Settled,
}

impl StatusFilter {
    fn as_str(self) -> &'static str {
        match self {
            StatusFilter::Unopened => "unopened",
            StatusFilter::Open => "open",
            StatusFilter::Closed => "closed",
            StatusFilter::Settled => "settled",
        }
    }
}

/// Side on Kalshi V2 orders (`yes` or `no`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderSide {
    Yes,
    No,
}

impl OrderSide {
    fn as_str(self) -> &'static str {
        match self {
            OrderSide::Yes => "yes",
            OrderSide::No => "no",
        }
    }
}

/// Action on Kalshi V2 orders (`buy` or `sell`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderAction {
    Buy,
    Sell,
}

impl OrderAction {
    fn as_str(self) -> &'static str {
        match self {
            OrderAction::Buy => "buy",
            OrderAction::Sell => "sell",
        }
    }
}

/// Time in force on Kalshi V2 orders.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeInForce {
    GoodTillCanceled,
    FillOrKill,
    ImmediateOrCancel,
}

impl TimeInForce {
    fn as_str(self) -> &'static str {
        match self {
            TimeInForce::GoodTillCanceled => "good_till_canceled",
            TimeInForce::FillOrKill => "fill_or_kill",
            TimeInForce::ImmediateOrCancel => "immediate_or_cancel",
        }
    }
}

/// Unified typed request forms on Kalshi Trade API v2 (reads + V2 order/RFQ writes).
///
/// Note: Legacy `/trade-api/v2/portfolio/orders` write endpoints return `410 Gone`; live V2
/// order writes use `/trade-api/v2/portfolio/events/orders*` per Kalshi's OpenAPI specs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Series,
    Events {
        status: Option<StatusFilter>,
        limit: u16,
        cursor: Option<String>,
    },
    Event {
        event_ticker: String,
    },
    Markets {
        status: Option<StatusFilter>,
        tickers: Option<Vec<String>>,
        event_ticker: Option<String>,
        series_ticker: Option<String>,
        limit: u16,
        cursor: Option<String>,
    },
    Market {
        ticker: String,
    },
    PortfolioBalance,
    PortfolioPositions {
        cursor: Option<String>,
    },
    PortfolioOrders {
        cursor: Option<String>,
    },
    PortfolioFills {
        cursor: Option<String>,
    },
    PortfolioSettlements {
        cursor: Option<String>,
    },
    IncentivePrograms {
        cursor: Option<String>,
    },
    CreateOrderV2 {
        ticker: String,
        client_order_id: String,
        side: OrderSide,
        action: OrderAction,
        /// Exact decimal string contract quantity (e.g. `"5.00"`).
        count_fp: String,
        /// Exact decimal string dollar price (e.g. `"0.5300"`).
        price_dollars: String,
        time_in_force: TimeInForce,
        post_only: bool,
        reduce_only: bool,
        expiration_ts: Option<i64>,
    },
    CancelOrderV2 {
        order_id: String,
    },
    AmendOrderV2 {
        order_id: String,
        ticker: String,
        side: OrderSide,
        action: OrderAction,
        client_order_id: String,
        updated_client_order_id: String,
        count_fp: String,
        price_dollars: String,
    },
    CreateRfqQuote {
        rfq_id: String,
        yes_bid_dollars: String,
        no_bid_dollars: String,
        rest_remainder: bool,
    },
    ConfirmRfqQuote {
        quote_id: String,
    },
    DeleteRfqQuote {
        quote_id: String,
    },
}

impl Request {
    pub fn operation_kind(&self) -> NormalizedOperationKind {
        match self {
            Request::Series
            | Request::Events { .. }
            | Request::Event { .. }
            | Request::Markets { .. }
            | Request::Market { .. }
            | Request::PortfolioBalance
            | Request::PortfolioPositions { .. }
            | Request::PortfolioOrders { .. }
            | Request::PortfolioFills { .. }
            | Request::PortfolioSettlements { .. }
            | Request::IncentivePrograms { .. } => NormalizedOperationKind::Read,
            Request::CreateOrderV2 { .. } => NormalizedOperationKind::CreateOrder,
            Request::CancelOrderV2 { .. } => NormalizedOperationKind::CancelOrder,
            Request::AmendOrderV2 { .. } => NormalizedOperationKind::ModifyOrder,
            Request::CreateRfqQuote { .. } => NormalizedOperationKind::CreateQuote,
            Request::ConfirmRfqQuote { .. } => NormalizedOperationKind::ConfirmQuote,
            Request::DeleteRfqQuote { .. } => NormalizedOperationKind::DeleteQuote,
        }
    }

    pub fn to_http(&self) -> Result<EncodedHttpRequest, Refusal> {
        let op = self.operation_kind();
        let json_headers = vec![("Content-Type".to_owned(), "application/json".to_owned())];
        match self {
            Request::Series => Ok(EncodedHttpRequest::get(
                HOST,
                "/trade-api/v2/series",
                None,
                false,
            )),
            Request::Events {
                status,
                limit,
                cursor,
            } => {
                if *limit == 0 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: "events limit must be >= 1".to_owned(),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(st) = status {
                    pairs.push(("status", st.as_str().to_owned()));
                }
                pairs.push(("limit", limit.to_string()));
                if let Some(c) = cursor {
                    if !c.is_empty() {
                        pairs.push(("cursor", c.clone()));
                    }
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/trade-api/v2/events",
                    encode_query(&pairs),
                    false,
                ))
            }
            Request::Event { event_ticker } => {
                if event_ticker.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "event_ticker",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    format!("/trade-api/v2/events/{}", percent_encode(event_ticker)),
                    None,
                    false,
                ))
            }
            Request::Markets {
                status,
                tickers,
                event_ticker,
                series_ticker,
                limit,
                cursor,
            } => {
                if *limit == 0 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: "markets limit must be >= 1".to_owned(),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(st) = status {
                    pairs.push(("status", st.as_str().to_owned()));
                }
                if let Some(list) = tickers {
                    if list.is_empty() {
                        return Err(Refusal::RequestBound {
                            parameter: "tickers",
                            detail: "tickers batch must contain at least 1 item".to_owned(),
                        });
                    }
                    pairs.push(("tickers", list.join(",")));
                }
                if let Some(et) = event_ticker {
                    pairs.push(("event_ticker", et.clone()));
                }
                if let Some(st) = series_ticker {
                    pairs.push(("series_ticker", st.clone()));
                }
                pairs.push(("limit", limit.to_string()));
                if let Some(c) = cursor {
                    if !c.is_empty() {
                        pairs.push(("cursor", c.clone()));
                    }
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/trade-api/v2/markets",
                    encode_query(&pairs),
                    false,
                ))
            }
            Request::Market { ticker } => {
                if ticker.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "ticker",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    format!("/trade-api/v2/markets/{}", percent_encode(ticker)),
                    None,
                    false,
                ))
            }
            Request::PortfolioBalance => Ok(EncodedHttpRequest::get(
                HOST,
                "/trade-api/v2/portfolio/balance",
                None,
                true,
            )),
            Request::PortfolioPositions { cursor } => Ok(paged_authed(
                "/trade-api/v2/portfolio/positions",
                cursor.as_deref(),
            )),
            Request::PortfolioOrders { cursor } => Ok(paged_authed(
                "/trade-api/v2/portfolio/orders",
                cursor.as_deref(),
            )),
            Request::PortfolioFills { cursor } => Ok(paged_authed(
                "/trade-api/v2/portfolio/fills",
                cursor.as_deref(),
            )),
            Request::PortfolioSettlements { cursor } => Ok(paged_authed(
                "/trade-api/v2/portfolio/settlements",
                cursor.as_deref(),
            )),
            Request::IncentivePrograms { cursor } => Ok(EncodedHttpRequest::get(
                HOST,
                "/trade-api/v2/incentive_programs",
                match cursor {
                    Some(c) if !c.is_empty() => encode_query(&[("cursor", c.clone())]),
                    Some(_) | None => None,
                },
                false,
            )),
            Request::CreateOrderV2 {
                ticker,
                client_order_id,
                side,
                action,
                count_fp,
                price_dollars,
                time_in_force,
                post_only,
                reduce_only,
                expiration_ts,
            } => {
                if ticker.is_empty() || client_order_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "ticker/client_order_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(count_fp, "count_fp")?;
                validate_exact_decimal(price_dollars, "price_dollars")?;
                let mut map = serde_json::Map::new();
                map.insert(
                    "ticker".to_owned(),
                    serde_json::Value::String(ticker.clone()),
                );
                map.insert(
                    "client_order_id".to_owned(),
                    serde_json::Value::String(client_order_id.clone()),
                );
                map.insert(
                    "side".to_owned(),
                    serde_json::Value::String(side.as_str().to_owned()),
                );
                map.insert(
                    "action".to_owned(),
                    serde_json::Value::String(action.as_str().to_owned()),
                );
                map.insert(
                    "count_fp".to_owned(),
                    serde_json::Value::String(count_fp.clone()),
                );
                let price_key = match side {
                    OrderSide::Yes => "yes_price_dollars",
                    OrderSide::No => "no_price_dollars",
                };
                map.insert(
                    price_key.to_owned(),
                    serde_json::Value::String(price_dollars.clone()),
                );
                map.insert(
                    "time_in_force".to_owned(),
                    serde_json::Value::String(time_in_force.as_str().to_owned()),
                );
                if *post_only {
                    map.insert("post_only".to_owned(), serde_json::Value::Bool(true));
                }
                if *reduce_only {
                    map.insert("reduce_only".to_owned(), serde_json::Value::Bool(true));
                }
                if let Some(exp) = expiration_ts {
                    map.insert(
                        "expiration_ts".to_owned(),
                        serde_json::Value::Number(serde_json::Number::from(*exp)),
                    );
                }
                let body = serde_json::to_vec(&serde_json::Value::Object(map)).map_err(|e| {
                    Refusal::BadFraming {
                        part: "kalshi_create_order_v2",
                        detail: e.to_string(),
                    }
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/trade-api/v2/portfolio/events/orders".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::CancelOrderV2 { order_id } => {
                if order_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "order_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "DELETE".to_owned(),
                    path: format!(
                        "/trade-api/v2/portfolio/events/orders/{}",
                        percent_encode(order_id)
                    ),
                    query: None,
                    headers: Vec::new(),
                    body: Vec::new(),
                    auth_required: true,
                })
            }
            Request::AmendOrderV2 {
                order_id,
                ticker,
                side,
                action,
                client_order_id,
                updated_client_order_id,
                count_fp,
                price_dollars,
            } => {
                if order_id.is_empty()
                    || ticker.is_empty()
                    || client_order_id.is_empty()
                    || updated_client_order_id.is_empty()
                {
                    return Err(Refusal::RequestBound {
                        parameter: "amend_order_v2",
                        detail: "order_id, ticker, and client_order_ids must be non-empty"
                            .to_owned(),
                    });
                }
                validate_exact_decimal(count_fp, "count_fp")?;
                validate_exact_decimal(price_dollars, "price_dollars")?;
                let price_key = match side {
                    OrderSide::Yes => "yes_price_dollars",
                    OrderSide::No => "no_price_dollars",
                };
                let mut map = serde_json::Map::new();
                map.insert(
                    "ticker".to_owned(),
                    serde_json::Value::String(ticker.clone()),
                );
                map.insert(
                    "side".to_owned(),
                    serde_json::Value::String(side.as_str().to_owned()),
                );
                map.insert(
                    "action".to_owned(),
                    serde_json::Value::String(action.as_str().to_owned()),
                );
                map.insert(
                    "client_order_id".to_owned(),
                    serde_json::Value::String(client_order_id.clone()),
                );
                map.insert(
                    "updated_client_order_id".to_owned(),
                    serde_json::Value::String(updated_client_order_id.clone()),
                );
                map.insert(
                    "count_fp".to_owned(),
                    serde_json::Value::String(count_fp.clone()),
                );
                map.insert(
                    price_key.to_owned(),
                    serde_json::Value::String(price_dollars.clone()),
                );
                let body = serde_json::to_vec(&serde_json::Value::Object(map)).map_err(|e| {
                    Refusal::BadFraming {
                        part: "kalshi_amend_order_v2",
                        detail: e.to_string(),
                    }
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: format!(
                        "/trade-api/v2/portfolio/events/orders/{}/amend",
                        percent_encode(order_id)
                    ),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::CreateRfqQuote {
                rfq_id,
                yes_bid_dollars,
                no_bid_dollars,
                rest_remainder,
            } => {
                if rfq_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "rfq_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(yes_bid_dollars, "yes_bid_dollars")?;
                validate_exact_decimal(no_bid_dollars, "no_bid_dollars")?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "rfq_id": rfq_id,
                    "yes_bid_dollars": yes_bid_dollars,
                    "no_bid_dollars": no_bid_dollars,
                    "rest_remainder": rest_remainder,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "kalshi_create_rfq_quote",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/trade-api/v2/communications/quotes".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::ConfirmRfqQuote { quote_id } => {
                if quote_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "quote_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "PUT".to_owned(),
                    path: format!(
                        "/trade-api/v2/communications/quotes/{}/confirm",
                        percent_encode(quote_id)
                    ),
                    query: None,
                    headers: Vec::new(),
                    body: Vec::new(),
                    auth_required: true,
                })
            }
            Request::DeleteRfqQuote { quote_id } => {
                if quote_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "quote_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "DELETE".to_owned(),
                    path: format!(
                        "/trade-api/v2/communications/quotes/{}",
                        percent_encode(quote_id)
                    ),
                    query: None,
                    headers: Vec::new(),
                    body: Vec::new(),
                    auth_required: true,
                })
            }
        }
    }
}

fn paged_authed(path: &'static str, cursor: Option<&str>) -> EncodedHttpRequest {
    EncodedHttpRequest::get(
        HOST,
        path,
        match cursor {
            Some(c) if !c.is_empty() => encode_query(&[("cursor", c.to_owned())]),
            Some(_) | None => None,
        },
        true,
    )
}

/// Wire projection of one Kalshi market object (from `/markets` or `/markets/{ticker}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarketProjection {
    pub ticker: String,
    pub event_ticker: Option<String>,
    pub mve_collection_ticker: Option<String>,
    pub status: Option<String>,
    pub close_time: Option<String>,
    pub created_time: Option<String>,
    pub subject_keys: Vec<SubjectKey>,
    pub pull_references: Vec<PullReference>,
}

/// Wire projection of one `/trade-api/v2/markets` page.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarketsPage {
    pub markets: Vec<MarketProjection>,
    /// Next pagination cursor (`None` when absent or empty string, attesting page end).
    pub cursor: Option<String>,
}

/// Wire projection of one `/trade-api/v2/events` page.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventsPage {
    pub event_tickers: Vec<String>,
    pub pull_references: Vec<PullReference>,
    pub cursor: Option<String>,
}

/// Decode one Kalshi market JSON object into its structural projection.
pub fn decode_market_object(obj: &JsonObject) -> Result<MarketProjection, Refusal> {
    let ticker = obj.req_str("ticker")?.to_owned();
    let event_ticker = obj.opt_nonempty_str("event_ticker")?.map(str::to_owned);
    let mve_collection_ticker = obj
        .opt_nonempty_str("mve_collection_ticker")?
        .map(str::to_owned);
    let status = obj.opt_nonempty_str("status")?.map(str::to_owned);
    let close_time = obj.opt_nonempty_str("close_time")?.map(str::to_owned);
    let created_time = obj.opt_nonempty_str("created_time")?.map(str::to_owned);

    let subject_keys = vec![SubjectKey::new("kalshi.market_ticker", ticker.clone())];
    let mut pull_references = Vec::new();
    if let Some(ref et) = event_ticker {
        pull_references.push(PullReference::new(
            "market_event",
            "kalshi.event_ticker",
            et.clone(),
        ));
    }
    if let Some(ref ct) = mve_collection_ticker {
        pull_references.push(PullReference::new(
            "mve_collection",
            "kalshi.mve_collection_ticker",
            ct.clone(),
        ));
    }
    if let Some(legs) = obj.opt_array("mve_selected_legs")? {
        for item in legs {
            let leg = item.as_obj("mve_selected_legs[]")?;
            if let Some(mt) = leg.opt_nonempty_str("market_ticker")? {
                pull_references.push(PullReference::new(
                    "mve_selected_leg_market",
                    "kalshi.market_ticker",
                    mt,
                ));
            }
            if let Some(et) = leg.opt_nonempty_str("event_ticker")? {
                pull_references.push(PullReference::new(
                    "mve_selected_leg_event",
                    "kalshi.event_ticker",
                    et,
                ));
            }
        }
    }

    Ok(MarketProjection {
        ticker,
        event_ticker,
        mve_collection_ticker,
        status,
        close_time,
        created_time,
        subject_keys,
        pull_references,
    })
}

/// Decode one standalone market JSON body (either `{"market": {...}}` or bare market object).
pub fn decode_market(bytes: &[u8]) -> Result<MarketProjection, Refusal> {
    let root = parse_object(bytes)?;
    match root.opt_obj("market")? {
        Some(inner) => decode_market_object(inner),
        None => decode_market_object(&root),
    }
}

/// Decode a `GET /trade-api/v2/markets` page response.
pub fn decode_markets_page(bytes: &[u8]) -> Result<MarketsPage, Refusal> {
    let root = parse_object(bytes)?;
    let arr = root.req_array("markets")?;
    let mut markets = Vec::with_capacity(arr.len());
    for item in arr {
        markets.push(decode_market_object(item.as_obj("markets[]")?)?);
    }
    let cursor = root.opt_nonempty_str("cursor")?.map(str::to_owned);
    Ok(MarketsPage { markets, cursor })
}

/// Decode a `GET /trade-api/v2/events` page response.
pub fn decode_events_page(bytes: &[u8]) -> Result<EventsPage, Refusal> {
    let root = parse_object(bytes)?;
    let arr = root.req_array("events")?;
    let mut event_tickers = Vec::with_capacity(arr.len());
    let mut pull_references = Vec::new();
    for item in arr {
        let ev = item.as_obj("events[]")?;
        let et = ev.req_str("event_ticker")?.to_owned();
        event_tickers.push(et);
        if let Some(st) = ev.opt_nonempty_str("series_ticker")? {
            pull_references.push(PullReference::new(
                "event_series",
                "kalshi.series_ticker",
                st,
            ));
        }
    }
    let cursor = root.opt_nonempty_str("cursor")?.map(str::to_owned);
    Ok(EventsPage {
        event_tickers,
        pull_references,
        cursor,
    })
}

/// Project one Kalshi Trade API v2 REST JSON body directly into [`Node`], slicing Kalshi's
/// RFC 3339 timestamps into verbatim calendar field tokens (§3.3).
pub fn project_node(bytes: &[u8]) -> Result<Node, Refusal> {
    use crate::tree::{slice_datetime_fields, DateTimeGrammar, SliceStep};
    const DT_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
        (&[SliceStep::Key(b"created_time")], DateTimeGrammar::Rfc3339),
        (&[SliceStep::Key(b"close_time")], DateTimeGrammar::Rfc3339),
        (
            &[
                SliceStep::Key(b"markets"),
                SliceStep::EachElement,
                SliceStep::Key(b"created_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"markets"),
                SliceStep::EachElement,
                SliceStep::Key(b"close_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"orders"),
                SliceStep::EachElement,
                SliceStep::Key(b"last_update_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"fills"),
                SliceStep::EachElement,
                SliceStep::Key(b"created_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"settlements"),
                SliceStep::EachElement,
                SliceStep::Key(b"settled_time"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"series"),
                SliceStep::EachElement,
                SliceStep::Key(b"last_updated_ts"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
        (
            &[
                SliceStep::Key(b"events"),
                SliceStep::EachElement,
                SliceStep::Key(b"last_updated_ts"),
            ],
            DateTimeGrammar::Rfc3339,
        ),
    ];
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DT_PATHS)?;
    Ok(node)
}
