//! Coinbase Advanced Trade REST v3 session grammar (`coinbase/api/v3/brokerage`).
//!
//! ONE unified [`Request`] enum covering every operation Coinbase Advanced Trade REST v3 admits
//! (Spot + US CFTC-regulated CDE product catalog reads, accounts/transaction_summary/CFM balance
//! and position reads, and order preview/create/edit/batch_cancel writes), all encoding to
//! [`EncodedHttpRequest`].

use crate::json::{parse_object, JsonObject};
use crate::tree::{
    parse_json_node, slice_datetime_fields, validate_exact_decimal, DateTimeGrammar, Node,
    SliceStep,
};
use crate::{
    encode_query, percent_encode, EncodedHttpRequest, NormalizedOperationKind, PullReference,
    Refusal, SubjectKey,
};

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

/// Order side on Coinbase Advanced Trade (`BUY` or `SELL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderSide {
    Buy,
    Sell,
}

impl OrderSide {
    fn as_str(self) -> &'static str {
        match self {
            OrderSide::Buy => "BUY",
            OrderSide::Sell => "SELL",
        }
    }
}

/// Limit-order configuration variants supported by Coinbase Advanced Trade v3.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrderConfiguration {
    LimitGtc {
        base_size: String,
        limit_price: String,
        post_only: bool,
    },
    LimitIoc {
        base_size: String,
        limit_price: String,
    },
    LimitFok {
        base_size: String,
        limit_price: String,
    },
}

/// Unified typed requests on Coinbase Advanced Trade REST v3 (reads + previews + writes).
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
    TransactionSummary {
        product_type: Option<ProductType>,
    },
    FuturesBalanceSummary,
    FuturesPositions,
    CreateOrder {
        client_order_id: String,
        product_id: String,
        side: OrderSide,
        configuration: OrderConfiguration,
    },
    PreviewOrder {
        product_id: String,
        side: OrderSide,
        configuration: OrderConfiguration,
    },
    EditOrder {
        order_id: String,
        price: String,
        size: String,
    },
    BatchCancel {
        order_ids: Vec<String>,
    },
}

fn encode_order_config(cfg: &OrderConfiguration) -> Result<serde_json::Value, Refusal> {
    match cfg {
        OrderConfiguration::LimitGtc {
            base_size,
            limit_price,
            post_only,
        } => {
            validate_exact_decimal(base_size, "base_size")?;
            validate_exact_decimal(limit_price, "limit_price")?;
            Ok(serde_json::json!({
                "limit_limit_gtc": {
                    "base_size": base_size,
                    "limit_price": limit_price,
                    "post_only": post_only,
                }
            }))
        }
        OrderConfiguration::LimitIoc {
            base_size,
            limit_price,
        } => {
            validate_exact_decimal(base_size, "base_size")?;
            validate_exact_decimal(limit_price, "limit_price")?;
            Ok(serde_json::json!({
                "sor_limit_ioc": {
                    "base_size": base_size,
                    "limit_price": limit_price,
                }
            }))
        }
        OrderConfiguration::LimitFok {
            base_size,
            limit_price,
        } => {
            validate_exact_decimal(base_size, "base_size")?;
            validate_exact_decimal(limit_price, "limit_price")?;
            Ok(serde_json::json!({
                "limit_limit_fok": {
                    "base_size": base_size,
                    "limit_price": limit_price,
                }
            }))
        }
    }
}

impl Request {
    pub fn operation_kind(&self) -> NormalizedOperationKind {
        match self {
            Request::PublicProducts { .. }
            | Request::PublicProduct { .. }
            | Request::Accounts { .. }
            | Request::TransactionSummary { .. }
            | Request::FuturesBalanceSummary
            | Request::FuturesPositions => NormalizedOperationKind::Read,
            Request::PreviewOrder { .. } => NormalizedOperationKind::PreviewMargin,
            Request::CreateOrder { .. } => NormalizedOperationKind::CreateOrder,
            Request::EditOrder { .. } => NormalizedOperationKind::ModifyOrder,
            Request::BatchCancel { .. } => NormalizedOperationKind::CancelOrder,
        }
    }

    pub fn to_http(&self) -> Result<EncodedHttpRequest, Refusal> {
        let op = self.operation_kind();
        let json_headers = vec![("Content-Type".to_owned(), "application/json".to_owned())];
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
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/api/v3/brokerage/market/products",
                    encode_query(&pairs),
                    false,
                ))
            }
            Request::PublicProduct { product_id } => {
                if product_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "product_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                Ok(EncodedHttpRequest::get(
                    HOST,
                    format!(
                        "/api/v3/brokerage/market/products/{}",
                        percent_encode(product_id)
                    ),
                    None,
                    false,
                ))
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
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/api/v3/brokerage/accounts",
                    encode_query(&pairs),
                    true,
                ))
            }
            Request::TransactionSummary { product_type } => {
                let query = match product_type {
                    Some(pt) => encode_query(&[("product_type", pt.as_str().to_owned())]),
                    None => None,
                };
                Ok(EncodedHttpRequest::get(
                    HOST,
                    "/api/v3/brokerage/transaction_summary",
                    query,
                    true,
                ))
            }
            Request::FuturesBalanceSummary => Ok(EncodedHttpRequest::get(
                HOST,
                "/api/v3/brokerage/cfm/balance_summary",
                None,
                true,
            )),
            Request::FuturesPositions => Ok(EncodedHttpRequest::get(
                HOST,
                "/api/v3/brokerage/cfm/positions",
                None,
                true,
            )),
            Request::CreateOrder {
                client_order_id,
                product_id,
                side,
                configuration,
            } => {
                if client_order_id.is_empty() || product_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "client_order_id/product_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                let cfg = encode_order_config(configuration)?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "client_order_id": client_order_id,
                    "product_id": product_id,
                    "side": side.as_str(),
                    "order_configuration": cfg,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "coinbase_create_order",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/api/v3/brokerage/orders".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::PreviewOrder {
                product_id,
                side,
                configuration,
            } => {
                if product_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "product_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                let cfg = encode_order_config(configuration)?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "product_id": product_id,
                    "side": side.as_str(),
                    "order_configuration": cfg,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "coinbase_preview_order",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: false,
                    retry_on_indeterminate_write: true,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/api/v3/brokerage/orders/preview".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::EditOrder {
                order_id,
                price,
                size,
            } => {
                if order_id.is_empty() {
                    return Err(Refusal::RequestBound {
                        parameter: "order_id",
                        detail: "must be non-empty".to_owned(),
                    });
                }
                validate_exact_decimal(price, "price")?;
                validate_exact_decimal(size, "size")?;
                let body = serde_json::to_vec(&serde_json::json!({
                    "order_id": order_id,
                    "price": price,
                    "size": size,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "coinbase_edit_order",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/api/v3/brokerage/orders/edit".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
            Request::BatchCancel { order_ids } => {
                if order_ids.is_empty() || order_ids.iter().any(String::is_empty) {
                    return Err(Refusal::RequestBound {
                        parameter: "order_ids",
                        detail: "must contain at least one non-empty order_id".to_owned(),
                    });
                }
                let body = serde_json::to_vec(&serde_json::json!({
                    "order_ids": order_ids,
                }))
                .map_err(|e| Refusal::BadFraming {
                    part: "coinbase_batch_cancel",
                    detail: e.to_string(),
                })?;
                Ok(EncodedHttpRequest {
                    op,
                    writes_log: op.writes_log(),
                    retry_on_indeterminate_write: false,
                    host: HOST.to_owned(),
                    method: "POST".to_owned(),
                    path: "/api/v3/brokerage/orders/batch_cancel".to_owned(),
                    query: None,
                    headers: json_headers,
                    body,
                    auth_required: true,
                })
            }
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
///
/// Production Coinbase Advanced Trade nests `has_next` and `next_cursor` inside `"pagination"`,
/// while older responses placed `has_next`/`cursor` at top level. Reads both and refuses any
/// contradictory pair rather than silently preferring one over the other.
pub fn decode_products_page(bytes: &[u8]) -> Result<ProductsPage, Refusal> {
    let root = parse_object(bytes)?;
    let arr = root.req_array("products")?;
    let mut products = Vec::with_capacity(arr.len());
    for item in arr {
        products.push(decode_product_object(item.as_obj("products[]")?)?);
    }
    let num_products = root.opt_u64("num_products")?;
    let (pag_has_next, pag_next_cursor) = match root.opt_obj("pagination")? {
        Some(pag) => (
            pag.opt_bool("has_next")?,
            pag.opt_nonempty_str("next_cursor")?.map(str::to_owned),
        ),
        None => (None, None),
    };
    let top_has_next = root.opt_bool("has_next")?;
    let top_cursor = root.opt_nonempty_str("cursor")?.map(str::to_owned);
    if let (Some(p), Some(t)) = (pag_has_next, top_has_next) {
        if p != t {
            return Err(Refusal::BadFraming {
                part: "pagination.has_next",
                detail: format!("contradictory pagination.has_next={p} vs top-level has_next={t}"),
            });
        }
    }
    if let (Some(ref p), Some(ref t)) = (&pag_next_cursor, &top_cursor) {
        if p != t {
            return Err(Refusal::BadFraming {
                part: "pagination.next_cursor",
                detail: format!(
                    "contradictory pagination.next_cursor={p:?} vs top-level cursor={t:?}"
                ),
            });
        }
    }
    let has_next = pag_has_next.or(top_has_next);
    let cursor = pag_next_cursor.or(top_cursor);
    Ok(ProductsPage {
        products,
        num_products,
        has_next,
        cursor,
    })
}

/// The date-time strings this grammar's projection slices into verbatim calendar field tokens
/// (§3.3), each by its path from a body's root. This is their one statement: the row compiler's
/// copy (`rows/schema_sources.json`, `apis`) is held to it by `codec`'s catalog test.
pub const DATE_TIME_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[(
    &[
        SliceStep::Key(b"accounts"),
        SliceStep::EachElement,
        SliceStep::Key(b"updated_at"),
    ],
    DateTimeGrammar::Rfc3339,
)];

/// Project one Coinbase Advanced Trade REST v3 JSON body directly into [`Node`], with
/// [`DATE_TIME_PATHS`] sliced.
pub fn project_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DATE_TIME_PATHS)?;
    Ok(node)
}
