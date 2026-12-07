//! Kalshi Trade API v2 REST session grammar (`kalshi/trade-api/v2`, read-only GET requests and
//! catalog/pagination projections).

use crate::json::{parse_object, JsonObject};
use crate::{encode_query, percent_encode, HttpGetRequest, PullReference, Refusal, SubjectKey};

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

/// Typed read-only GET request forms on Kalshi Trade API v2.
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
}

impl Request {
    pub fn to_http_get(&self) -> Result<HttpGetRequest, Refusal> {
        match self {
            Request::Series => Ok(HttpGetRequest {
                host: HOST,
                path: "/trade-api/v2/series".to_owned(),
                query: None,
                auth_required: false,
            }),
            Request::Events {
                status,
                limit,
                cursor,
            } => {
                if *limit == 0 || *limit > MAX_EVENTS_LIMIT {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!(
                            "events limit must be in 1..={MAX_EVENTS_LIMIT}, got {limit}"
                        ),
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
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/trade-api/v2/events".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: false,
                })
            }
            Request::Event { event_ticker } => {
                if event_ticker.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "event_ticker",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: format!("/trade-api/v2/events/{}", percent_encode(event_ticker)),
                    query: None,
                    auth_required: false,
                })
            }
            Request::Markets {
                status,
                tickers,
                event_ticker,
                series_ticker,
                limit,
                cursor,
            } => {
                if *limit == 0 || *limit > MAX_MARKETS_LIMIT {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!(
                            "markets limit must be in 1..={MAX_MARKETS_LIMIT}, got {limit}"
                        ),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(st) = status {
                    pairs.push(("status", st.as_str().to_owned()));
                }
                if let Some(list) = tickers {
                    if list.is_empty() || list.len() > MAX_MARKETS_TICKERS_BATCH {
                        return Err(Refusal::RequestBound {
                            parameter: "tickers",
                            detail: format!(
                                "tickers batch must have 1..={MAX_MARKETS_TICKERS_BATCH} items, got {}",
                                list.len()
                            ),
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
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/trade-api/v2/markets".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: false,
                })
            }
            Request::Market { ticker } => {
                if ticker.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "ticker",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: format!("/trade-api/v2/markets/{}", percent_encode(ticker)),
                    query: None,
                    auth_required: false,
                })
            }
            Request::PortfolioBalance => Ok(HttpGetRequest {
                host: HOST,
                path: "/trade-api/v2/portfolio/balance".to_owned(),
                query: None,
                auth_required: true,
            }),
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
            Request::IncentivePrograms { cursor } => Ok(HttpGetRequest {
                host: HOST,
                path: "/trade-api/v2/incentive_programs".to_owned(),
                query: match cursor {
                    Some(c) if !c.is_empty() => encode_query(&[("cursor", c.clone())]),
                    Some(_) | None => None,
                },
                auth_required: false,
            }),
        }
    }
}

fn paged_authed(path: &'static str, cursor: Option<&str>) -> HttpGetRequest {
    HttpGetRequest {
        host: HOST,
        path: path.to_owned(),
        query: match cursor {
            Some(c) if !c.is_empty() => encode_query(&[("cursor", c.to_owned())]),
            Some(_) | None => None,
        },
        auth_required: true,
    }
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
