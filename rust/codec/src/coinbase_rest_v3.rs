//! Coinbase Advanced Trade REST v3 session grammar (`coinbase/api/v3/brokerage`, read-only
//! GET requests and product catalog projections for Spot and CFTC-regulated CDE futures).

use crate::json::{parse_object, JsonObject};
use crate::{encode_query, percent_encode, HttpGetRequest, PullReference, Refusal, SubjectKey};

/// Grammar identifier and default host.
pub const GRAMMAR: &str = "coinbase/api/v3/brokerage";
pub const HOST: &str = "api.coinbase.com";

/// Documented product_type filter on `/api/v3/brokerage/market/products`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProductType {
    Spot,
    Future,
}

impl ProductType {
    fn as_str(self) -> &'static str {
        match self {
            ProductType::Spot => "SPOT",
            ProductType::Future => "FUTURE",
        }
    }

    fn parse(raw: &str) -> Result<Self, Refusal> {
        match raw {
            "SPOT" => Ok(ProductType::Spot),
            "FUTURE" => Ok(ProductType::Future),
            other => Err(Refusal::UnknownVariant {
                field: "product_type",
                value: other.to_owned(),
            }),
        }
    }
}

/// Typed read-only GET requests on Coinbase Advanced Trade REST v3.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    PublicProducts {
        product_type: Option<ProductType>,
        limit: u16,
        offset: Option<u32>,
    },
    PublicProduct {
        product_id: String,
    },
    Accounts {
        limit: u16,
        cursor: Option<String>,
    },
    FuturesBalanceSummary,
    FuturesPositions,
}

impl Request {
    pub fn to_http_get(&self) -> Result<HttpGetRequest, Refusal> {
        match self {
            Request::PublicProducts {
                product_type,
                limit,
                offset,
            } => {
                if *limit == 0 || *limit > 1_000 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("products limit must be in 1..=1000, got {limit}"),
                    });
                }
                let mut pairs = Vec::new();
                if let Some(pt) = product_type {
                    pairs.push(("product_type", pt.as_str().to_owned()));
                }
                pairs.push(("limit", limit.to_string()));
                if let Some(off) = offset {
                    pairs.push(("offset", off.to_string()));
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: "/api/v3/brokerage/market/products".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: false,
                })
            }
            Request::PublicProduct { product_id } => {
                if product_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "product_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(HttpGetRequest {
                    host: HOST,
                    path: format!(
                        "/api/v3/brokerage/market/products/{}",
                        percent_encode(product_id)
                    ),
                    query: None,
                    auth_required: false,
                })
            }
            Request::Accounts { limit, cursor } => {
                if *limit == 0 || *limit > 250 {
                    return Err(Refusal::RequestBound {
                        parameter: "limit",
                        detail: format!("accounts limit must be in 1..=250, got {limit}"),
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
                    path: "/api/v3/brokerage/accounts".to_owned(),
                    query: encode_query(&pairs),
                    auth_required: true,
                })
            }
            Request::FuturesBalanceSummary => Ok(HttpGetRequest {
                host: HOST,
                path: "/api/v3/brokerage/cfm/balance_summary".to_owned(),
                query: None,
                auth_required: true,
            }),
            Request::FuturesPositions => Ok(HttpGetRequest {
                host: HOST,
                path: "/api/v3/brokerage/cfm/positions".to_owned(),
                query: None,
                auth_required: true,
            }),
        }
    }
}

/// Wire projection of one Coinbase product catalog object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProductProjection {
    pub product_id: String,
    pub product_type: ProductType,
    pub product_venue: Option<String>,
    pub contract_code: Option<String>,
    pub contract_root_unit: Option<String>,
    pub future_venue: Option<String>,
    pub trading_disabled: Option<bool>,
    pub subject_keys: Vec<SubjectKey>,
    pub pull_references: Vec<PullReference>,
}

/// Wire projection of a `/api/v3/brokerage/market/products` list response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProductsPage {
    pub products: Vec<ProductProjection>,
    pub num_products: Option<u64>,
    pub has_next: Option<bool>,
    pub cursor: Option<String>,
}

/// Decode one Coinbase product JSON object.
pub fn decode_product_object(obj: &JsonObject) -> Result<ProductProjection, Refusal> {
    let product_id = obj.req_str("product_id")?.to_owned();
    let product_type = ProductType::parse(obj.req_str("product_type")?)?;
    let product_venue = obj.opt_nonempty_str("product_venue")?.map(str::to_owned);
    let trading_disabled = obj.opt_bool("trading_disabled")?;

    let (contract_code, contract_root_unit, future_venue) =
        match obj.opt_obj("future_product_details")? {
            Some(fpd) => (
                fpd.opt_nonempty_str("contract_code")?.map(str::to_owned),
                fpd.opt_nonempty_str("contract_root_unit")?
                    .map(str::to_owned),
                fpd.opt_nonempty_str("venue")?.map(str::to_owned),
            ),
            None => (None, None, None),
        };

    let subject_keys = vec![SubjectKey::new("coinbase.product_id", product_id.clone())];
    let mut pull_references = Vec::new();
    if let Some(ref root_unit) = contract_root_unit {
        pull_references.push(PullReference::new(
            "contract_root_unit",
            "coinbase.asset_root",
            root_unit.clone(),
        ));
    }
    if let Some(ref code) = contract_code {
        pull_references.push(PullReference::new(
            "contract_code",
            "coinbase.contract_code",
            code.clone(),
        ));
    }
    if let Some(base) = obj.opt_nonempty_str("base_currency_id")? {
        pull_references.push(PullReference::new(
            "base_currency",
            "coinbase.currency",
            base,
        ));
    }
    if let Some(quote) = obj.opt_nonempty_str("quote_currency_id")? {
        pull_references.push(PullReference::new(
            "quote_currency",
            "coinbase.currency",
            quote,
        ));
    }

    Ok(ProductProjection {
        product_id,
        product_type,
        product_venue,
        contract_code,
        contract_root_unit,
        future_venue,
        trading_disabled,
        subject_keys,
        pull_references,
    })
}

/// Decode one standalone product JSON object.
pub fn decode_product(bytes: &[u8]) -> Result<ProductProjection, Refusal> {
    let root = parse_object(bytes)?;
    decode_product_object(&root)
}

/// Decode a `GET /api/v3/brokerage/market/products` response body.
pub fn decode_products_page(bytes: &[u8]) -> Result<ProductsPage, Refusal> {
    let root = parse_object(bytes)?;
    let arr = root.req_array("products")?;
    let mut products = Vec::with_capacity(arr.len());
    for item in arr {
        products.push(decode_product_object(item.as_obj("products[]")?)?);
    }
    let num_products = root.opt_u64("num_products")?;
    let has_next = root.opt_bool("has_next")?;
    let cursor = root.opt_nonempty_str("cursor")?.map(str::to_owned);
    Ok(ProductsPage {
        products,
        num_products,
        has_next,
        cursor,
    })
}
