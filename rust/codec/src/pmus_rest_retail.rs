//! Polymarket US Retail REST session grammar (`polymarket-us/v1/rest`): the reader of Polymarket
//! US's replies. What the desk sends is described by the rows compiled from its OpenAPI documents
//! and written by [`crate::encode`].

use crate::json::parse_object;
use crate::tree::{parse_json_node, slice_datetime_fields, DateTimeGrammar, Node, SliceStep};
use crate::{PullReference, Refusal, SubjectKey};

/// Grammar identifier.
pub const GRAMMAR: &str = "polymarket-us/v1/rest";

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
/// copy (`apis` in `rows/sources/<origin>.json`) is held to it by `codec`'s catalog test.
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
    (
        &[
            SliceStep::Key(b"events"),
            SliceStep::EachElement,
            SliceStep::Key(b"updatedAt"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"events"),
            SliceStep::EachElement,
            SliceStep::Key(b"markets"),
            SliceStep::EachElement,
            SliceStep::Key(b"updatedAt"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"events"),
            SliceStep::EachElement,
            SliceStep::Key(b"markets"),
            SliceStep::EachElement,
            SliceStep::Key(b"assetPriceTerms"),
            SliceStep::Key(b"windowStart"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"events"),
            SliceStep::EachElement,
            SliceStep::Key(b"markets"),
            SliceStep::EachElement,
            SliceStep::Key(b"assetPriceTerms"),
            SliceStep::Key(b"windowEnd"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"marketData"),
            SliceStep::Key(b"transactTime"),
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
