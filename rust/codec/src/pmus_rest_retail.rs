//! Polymarket US Retail REST session grammar (`polymarket-us/v1/rest`, read-only GET requests
//! and authoritative market-status / settlement / catalog projections).

use crate::json::parse_object;
use crate::{encode_query, percent_encode, HttpGetRequest, PullReference, Refusal, SubjectKey};

/// Grammar identifier and default retail host.
pub const GRAMMAR: &str = "polymarket-us/v1/rest";
pub const HOST: &str = "api.polymarket.us";

/// Typed read-only GET request forms on Polymarket US Retail REST API.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Markets {
        closed: Option<bool>,
        limit: u16,
        offset: u32,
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
    PortfolioBalances,
    PortfolioPositions,
    PortfolioOrders,
    PortfolioActivities {
        cursor: Option<String>,
    },
}

impl Request {
    pub fn to_http_get(&self) -> Result<HttpGetRequest, Refusal> {
        match self {
            Request::Markets {
                closed,
                limit,
                offset,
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
                pairs.push(("offset", offset.to_string()));
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/v1/markets".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: false,
                })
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
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/v1/events".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: false,
                })
            }
            Request::MarketBySlug { slug } => {
                if slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: format!("/v1/market/slug/{}", percent_encode(slug)),
                    query: None,
                    auth_required: false,
                })
            }
            Request::MarketSettlement { slug } => {
                if slug.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "slug",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: format!("/v1/markets/{}/settlement", percent_encode(slug)),
                    query: None,
                    auth_required: false,
                })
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
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/v1/rfqs".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: true,
                })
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
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/v1/rfqs/trades".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: true,
                })
            }
            Request::PortfolioBalances => Ok(HttpGetRequest {
                host: HOST,
                path: "/v1/portfolio/balances".to_owned(),
                query: None,
                auth_required: true,
            }),
            Request::PortfolioPositions => Ok(HttpGetRequest {
                host: HOST,
                path: "/v1/portfolio/positions".to_owned(),
                query: None,
                auth_required: true,
            }),
            Request::PortfolioOrders => Ok(HttpGetRequest {
                host: HOST,
                path: "/v1/portfolio/orders".to_owned(),
                query: None,
                auth_required: true,
            }),
            Request::PortfolioActivities { cursor } => Ok(HttpGetRequest {
                host: HOST,
                path: "/v1/portfolio/activities".to_owned(),
                query: match cursor {
                    Some(c) if !c.is_empty() => encode_query(&[("cursor", c.clone())]),
                    Some(_) | None => None,
                },
                auth_required: true,
            }),
        }
    }
}

/// Closed retail `market.status` enumeration on `GET /v1/market/slug/{slug}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetailMarketStatus {
    Unspecified,
    Open,
    Closed,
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

/// Decode `GET /v1/market/slug/{slug}` response bytes.
pub fn decode_market_slug(bytes: &[u8]) -> Result<MarketSlugProjection, Refusal> {
    let root = parse_object(bytes)?;
    let market = root.req_obj("market")?;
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
