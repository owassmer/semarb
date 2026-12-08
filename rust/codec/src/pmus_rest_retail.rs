//! Polymarket US Retail REST session grammar (`polymarket-us/v1/rest`).
//!
//! ONE unified [`Request`] enum covering every operation the Polymarket US Retail REST API admits
//! (catalog reads, authoritative market status/settlement reads, authenticated account/portfolio
//! read-backs, order preview/create/modify/cancel with mandatory typed `reduce_only`, and RFQ
//! quotes), all encoding to [`EncodedHttpRequest`].

use crate::json::parse_object;
use crate::tree::{
    parse_json_node, slice_datetime_fields, validate_exact_decimal, DateTimeGrammar, Node,
    SliceStep,
};
use crate::{
    encode_query, percent_encode, EncodedHttpRequest, NormalizedOperationKind, PullReference,
    Refusal, SubjectKey,
};

/// Grammar identifier and default retail host.
pub const GRAMMAR: &str = "polymarket-us/v1/rest";
pub const HOST: &str = "api.polymarket.us";

/// Polymarket US order intent (`ORDER_INTENT_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderIntent {
    BuyLong,
    SellLong,
    BuyShort,
    SellShort,
}

impl OrderIntent {
    fn as_str(self) -> &'static str {
        match self {
            OrderIntent::BuyLong => "ORDER_INTENT_BUY_LONG",
            OrderIntent::SellLong => "ORDER_INTENT_SELL_LONG",
            OrderIntent::BuyShort => "ORDER_INTENT_BUY_SHORT",
            OrderIntent::SellShort => "ORDER_INTENT_SELL_SHORT",
        }
    }
}

/// Polymarket US order type (`ORDER_TYPE_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderType {
    Limit,
    Market,
}

impl OrderType {
    fn as_str(self) -> &'static str {
        match self {
            OrderType::Limit => "ORDER_TYPE_LIMIT",
            OrderType::Market => "ORDER_TYPE_MARKET",
        }
    }
}

/// Polymarket US time in force (`TIME_IN_FORCE_*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeInForce {
    GoodTillCancel,
    ImmediateOrCancel,
    FillOrKill,
    Day,
}

impl TimeInForce {
    fn as_str(self) -> &'static str {
        match self {
            TimeInForce::GoodTillCancel => "TIME_IN_FORCE_GOOD_TILL_CANCEL",
            TimeInForce::ImmediateOrCancel => "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
            TimeInForce::FillOrKill => "TIME_IN_FORCE_FILL_OR_KILL",
            TimeInForce::Day => "TIME_IN_FORCE_DAY",
        }
    }
}

/// Unified typed request forms on Polymarket US Retail REST API.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Markets {
        closed: Option<bool>,
        limit: u16,
        offset: u32,
        page_token: Option<String>,
    },
    Events {
        closed: Option<bool>,
        limit: u16,
        offset: u32,
    },
    MarketBySlug {
        slug: String,
    },
    MarketSettlement {
        slug: String,
    },
    Rfqs {
        limit: u16,
        cursor: Option<String>,
    },
    RfqTrades {
        limit: u16,
        cursor: Option<String>,
    },
    AccountBalances,
    PortfolioPositions {
        cursor: Option<String>,
    },
    OrdersOpen,
    PortfolioActivities {
        cursor: Option<String>,
    },
    CreateOrder {
        market_slug: String,
        intent: OrderIntent,
        order_type: OrderType,
        /// Exact decimal string dollar price (e.g. `"0.5300"`).
        price_dollars: String,
        /// Exact decimal string contract quantity (e.g. `"5"`).
        quantity: String,
        tif: TimeInForce,
        post_only: bool,
        /// The order's `reduceOnly` flag, stated on every Polymarket US order.
        reduce_only: bool,
    },
    PreviewOrder {
        market_slug: String,
        intent: OrderIntent,
        order_type: OrderType,
        price_dollars: String,
        quantity: String,
        tif: TimeInForce,
        post_only: bool,
        reduce_only: bool,
    },
    ModifyOrder {
        order_id: String,
        market_slug: String,
        price_dollars: String,
        quantity: String,
    },
    CancelOrder {
        order_id: String,
        market_slug: String,
    },
    CreateRfqQuote {
        rfq_id: String,
        bid_price_dollars: Option<String>,
        ask_price_dollars: Option<String>,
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
            Request::Markets { .. }
            | Request::Events { .. }
            | Request::MarketBySlug { .. }
            | Request::MarketSettlement { .. }
            | Request::Rfqs { .. }
            | Request::RfqTrades { .. }
            | Request::AccountBalances
            | Request::PortfolioPositions { .. }
            | Request::OrdersOpen
            | Request::PortfolioActivities { .. } => NormalizedOperationKind::Read,
            Request::PreviewOrder { .. } => NormalizedOperationKind::PreviewMargin,
            Request::CreateOrder { .. } => NormalizedOperationKind::CreateOrder,
            Request::ModifyOrder { .. } => NormalizedOperationKind::ModifyOrder,
            Request::CancelOrder { .. } => NormalizedOperationKind::CancelOrder,
            Request::CreateRfqQuote { .. } => NormalizedOperationKind::CreateQuote,
            Request::ConfirmRfqQuote { .. } => NormalizedOperationKind::ConfirmQuote,
            Request::DeleteRfqQuote { .. } => NormalizedOperationKind::DeleteQuote,
        }
    }

    pub fn to_http(&self) -> Result<EncodedHttpRequest, Refusal> {
        let op = self.operation_kind();
        let json_headers = vec![("Content-Type".to_owned(), "application/json".to_owned())];
        match self {
            Request::Markets {
                closed,
                limit,
                offset,
                page_token,
            } => {
                if *limit == 0 || *limit > 500 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("markets limit must be in 1..=500, got {limit}"),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(c) = closed {
                    pairs.push(("closed", c.to_string()));
                }
                pairs.push(("limit", limit.to_string()));
                if let Some(tok) = page_token {
                    if !tok.is_empty() {
                        pairs.push(("pageToken", tok.clone()));
                    }
                } else {
                    pairs.push(("offset", offset.to_string()));
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/v1/markets",
                    encode_query(&pairs),
                    false,
                ))
            }
            Request::Events {
                closed,
                limit,
                offset,
            } => {
                if *limit == 0 || *limit > 500 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("events limit must be in 1..=500, got {limit}"),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(c) = closed {
                    pairs.push(("closed", c.to_string()));
                }
                pairs.push(("limit", limit.to_string()));
                pairs.push(("offset", offset.to_string()));
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/v1/events",
                    encode_query(&pairs),
                    false,
                ))
            }
            Request::MarketBySlug { slug } => {
                if slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    format!("/v1/market/slug/{}", percent_encode(slug)),
                    None,
                    false,
                ))
            }
            Request::MarketSettlement { slug } => {
                if slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    format!("/v1/markets/{}/settlement", percent_encode(slug)),
                    None,
                    false,
                ))
            }
            Request::Rfqs { limit, cursor } => {
                if *limit == 0 || *limit > 500 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("rfqs limit must be in 1..=500, got {limit}"),
                    });
                }
                let mut pairs = vec![("limit", limit.to_string())];
                if let Some(c) = cursor {
                    if !c.is_empty() {
                        pairs.push(("cursor", c.clone()));
                    }
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/v1/rfqs",
                    encode_query(&pairs),
                    true,
                ))
            }
            Request::RfqTrades { limit, cursor } => {
                if *limit == 0 || *limit > 500 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("rfq_trades limit must be in 1..=500, got {limit}"),
                    });
                }
                let mut pairs = vec![("limit", limit.to_string())];
                if let Some(c) = cursor {
                    if !c.is_empty() {
                        pairs.push(("cursor", c.clone()));
                    }
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/v1/rfqs/trades",
                    encode_query(&pairs),
                    true,
                ))
            }
            Request::AccountBalances => Ok(EncodedHttpRequest::get(
                HOST,
                "/v1/account/balances",
                None,
                true,
            )),
            Request::PortfolioPositions { cursor } => Ok(EncodedHttpRequest::get(
                HOST,
                "/v1/portfolio/positions",
                match cursor {
                    Some(c) if !c.is_empty() => encode_query(&[("cursor", c.clone())]),
                    Some(_) | None => None,
                },
                true,
            )),
            Request::OrdersOpen => Ok(EncodedHttpRequest::get(HOST, "/v1/orders/open", None, true)),
            Request::PortfolioActivities { cursor } => Ok(EncodedHttpRequest::get(
                HOST,
                "/v1/portfolio/activities",
                match cursor {
                    Some(c) if !c.is_empty() => encode_query(&[("cursor", c.clone())]),
                    Some(_) | None => None,
                },
                true,
            )),
            Request::CreateOrder {
                market_slug,
                intent,
                order_type,
                price_dollars,
                quantity,
                tif,
                post_only,
                reduce_only,
            }
            | Request::PreviewOrder {
                market_slug,
                intent,
                order_type,
                price_dollars,
                quantity,
                tif,
                post_only,
                reduce_only,
            } => {
                if market_slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "market_slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(price_dollars, "price_dollars")?;
                validate_exact_decimal(quantity, "quantity")?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "marketSlug": market_slug,
                    "intent": intent.as_str(),
                    "type": order_type.as_str(),
                    "price": { "value": price_dollars, "currency": "USD" },
                    "quantity": quantity,
                    "tif": tif.as_str(),
                    "postOnly": post_only,
                    "reduceOnly": reduce_only,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "pmus_order_body",
                    detail: e.to_string(),
                })?;
                let path = if matches!(self, Request::PreviewOrder { .. }) {
                    "/v1/orders/preview"
                } else {
                    "/v1/orders"
                };
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: !op.writes_log(),
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: path.to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::ModifyOrder {
                order_id,
                market_slug,
                price_dollars,
                quantity,
            } => {
                if order_id.is_empty() || market_slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "order_id/market_slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(price_dollars, "price_dollars")?;
                validate_exact_decimal(quantity, "quantity")?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "marketSlug": market_slug,
                    "price": { "value": price_dollars, "currency": "USD" },
                    "quantity": quantity,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "pmus_modify_order",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: format!("/v1/order/{}/modify", percent_encode(order_id)),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::CancelOrder {
                order_id,
                market_slug,
            } => {
                if order_id.is_empty() || market_slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "order_id/market_slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                let body = serde_json::to_vec(&serde_json::json!({
                    "marketSlug": market_slug,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "pmus_cancel_order",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: format!("/v1/order/{}/cancel", percent_encode(order_id)),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::CreateRfqQuote {
                rfq_id,
                bid_price_dollars,
                ask_price_dollars,
            } => {
                if rfq_id.is_empty() || (bid_price_dollars.is_none() && ask_price_dollars.is_none())
                {
                    return Err(Refusal::RequestBound {
                        parameter: "create_rfq_quote",
                        detail: "rfq_id and at least one bid/ask price required".to_owned(),
                    });
                }
                let mut map = serde_json::Map::new();
                map.insert(
                    "rfqId".to_owned(),
                    serde_json::Value::String(rfq_id.clone()),
                );
                if let Some(b) = bid_price_dollars {
                    validate_exact_decimal(b, "bid_price_dollars")?;
                    map.insert(
                        "bidPrice".to_owned(),
                        serde_json::json!({ "value": b, "currency": "USD" }),
                    );
                }
                if let Some(a) = ask_price_dollars {
                    validate_exact_decimal(a, "ask_price_dollars")?;
                    map.insert(
                        "askPrice".to_owned(),
                        serde_json::json!({ "value": a, "currency": "USD" }),
                    );
                }
                let body = serde_json::to_vec(&serde_json::Value::Object(map)).map_err(|e| {
                    Refusal::BadFraming {
                        part: "pmus_create_rfq_quote",
                        detail: e.to_string(),
                    }
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/v1/rfqs/quotes".to_owned(),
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
                    method: "POST".to_owned(),
                    path: format!("/v1/rfqs/quotes/{}/confirm", percent_encode(quote_id)),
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
                    path: format!("/v1/rfqs/quotes/{}", percent_encode(quote_id)),
                    query: None,
                    headers: Vec::new(),
                    body: Vec::new(),
                    auth_required: true,
                })
            }
        }
    }
}

/// Closed retail `market.status` enumeration on `GET /v1/market/slug/{slug}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetailMarketStatus {
    Unspecified,
    Open,
    Closed,
    Resolving,
    Resolved,
    Paused,
    Canceled,
}

impl RetailMarketStatus {
    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "MARKET_STATUS_UNSPECIFIED" => Ok(RetailMarketStatus::Unspecified),
            "MARKET_STATUS_OPEN" => Ok(RetailMarketStatus::Open),
            "MARKET_STATUS_CLOSED" => Ok(RetailMarketStatus::Closed),
            "MARKET_STATUS_RESOLVING" => Ok(RetailMarketStatus::Resolving),
            "MARKET_STATUS_RESOLVED" => Ok(RetailMarketStatus::Resolved),
            "MARKET_STATUS_PAUSED" => Ok(RetailMarketStatus::Paused),
            "MARKET_STATUS_CANCELED" => Ok(RetailMarketStatus::Canceled),
            other => Err(Refusal::UnknownVariant {
                field: "market.status",
                value: other.to_owned(),
            }),
        }
    }
}

/// Wire projection of `GET /v1/market/slug/{slug}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarketSlugProjection {
    pub slug: String,
    pub status: Option<RetailMarketStatus>,
    pub closed: Option<bool>,
    pub contract_terms_url: Option<String>,
    pub asset_symbol: Option<String>,
    pub subject_keys: Vec<SubjectKey>,
    pub pull_references: Vec<PullReference>,
}

/// Wire projection of `GET /v1/markets` paged catalog response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MarketsCatalogPage {
    pub markets: Vec<MarketSlugProjection>,
    pub next_page_token: Option<String>,
}

/// Decode one PMUS market JSON object.
fn decode_market_inner(market: &crate::json::JsonObject) -> Result<MarketSlugProjection, Refusal> {
    let slug = market.req_str("slug")?.to_owned();
    let status = match market.opt_nonempty_str("status")? {
        Some(s) => Some(RetailMarketStatus::parse(s)?),
        None => None,
    };
    let closed = market.opt_bool("closed")?;
    let contract_terms_url = market
        .opt_nonempty_str("contractTermsUrl")?
        .map(str::to_owned);
    let asset_symbol = match market.opt_obj("assetPriceTerms")? {
        Some(apt) => match apt.opt_obj("asset")? {
            Some(asset) => asset.opt_nonempty_str("symbol")?.map(str::to_owned),
            None => None,
        },
        None => None,
    };
    let subject_keys = vec![SubjectKey::new("pmus.market_slug", slug.clone())];
    let mut pull_references = Vec::new();
    if let Some(ref url) = contract_terms_url {
        pull_references.push(PullReference::new(
            "contract_terms_pdf",
            "http.url",
            url.clone(),
        ));
    }
    if let Some(ref sym) = asset_symbol {
        pull_references.push(PullReference::new(
            "reference_asset",
            "pmus.asset_symbol",
            sym.clone(),
        ));
    }
    Ok(MarketSlugProjection {
        slug,
        status,
        closed,
        contract_terms_url,
        asset_symbol,
        subject_keys,
        pull_references,
    })
}

/// Decode `GET /v1/market/slug/{slug}` response bytes.
pub fn decode_market_slug(bytes: &[u8]) -> Result<MarketSlugProjection, Refusal> {
    let root = parse_object(bytes)?;
    let market = root.req_obj("market")?;
    decode_market_inner(market)
}

/// Decode `GET /v1/markets` paged catalog response bytes.
pub fn decode_markets_catalog_page(bytes: &[u8]) -> Result<MarketsCatalogPage, Refusal> {
    let root = parse_object(bytes)?;
    let arr = root.req_array("markets")?;
    let mut markets = Vec::with_capacity(arr.len());
    for item in arr {
        markets.push(decode_market_inner(item.as_obj("markets[]")?)?);
    }
    let next_page_token = root.opt_nonempty_str("nextPageToken")?.map(str::to_owned);
    Ok(MarketsCatalogPage {
        markets,
        next_page_token,
    })
}

/// Wire projection of `GET /v1/markets/{slug}/settlement` (both HTTP 200 and HTTP 404).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SettlementProjection {
    Resolved {
        slug: String,
        /// Exact canonical decimal representation of the wire `settlement` number.
        settlement_decimal: String,
    },
    UnsettledNotFound {
        code: i64,
        message: String,
    },
}

/// Decode `GET /v1/markets/{slug}/settlement` given the HTTP response status and body bytes.
pub fn decode_settlement(http_status: u16, bytes: &[u8]) -> Result<SettlementProjection, Refusal> {
    let root = parse_object(bytes)?;
    match http_status {
        200 => {
            let slug = root.req_str("slug")?.to_owned();
            let settlement_decimal = root.req_number_string("settlement")?;
            Ok(SettlementProjection::Resolved {
                slug,
                settlement_decimal,
            })
        }
        404 => {
            let code = root.req_i64("code")?;
            let message = root.req_str("message")?.to_owned();
            Ok(SettlementProjection::UnsettledNotFound { code, message })
        }
        other => Err(Refusal::UnknownVariant {
            field: "http_status",
            value: other.to_string(),
        }),
    }
}

/// The date-time strings this grammar's projection slices into verbatim calendar field tokens
/// (§3.3), each by its path from a body's root. This is their one statement: the row compiler's
/// copy (`rows/schema_sources.json`, `apis`) is held to it by `codec`'s catalog test.
pub const DATE_TIME_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
    (
        &[SliceStep::Key(b"market"), SliceStep::Key(b"updatedAt")],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"activities"),
            SliceStep::EachElement,
            SliceStep::Key(b"accountBalanceChange"),
            SliceStep::Key(b"updateTime"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"activities"),
            SliceStep::EachElement,
            SliceStep::Key(b"trade"),
            SliceStep::Key(b"aggressorExecution"),
            SliceStep::Key(b"transactTime"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"markets"),
            SliceStep::EachElement,
            SliceStep::Key(b"createdAt"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
];

/// Project one PMUS Retail REST JSON body directly into [`Node`], with [`DATE_TIME_PATHS`]
/// sliced.
pub fn project_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DATE_TIME_PATHS)?;
    Ok(node)
}
