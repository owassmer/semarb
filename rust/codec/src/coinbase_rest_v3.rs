//! Coinbase Advanced Trade REST v3 session grammar (`coinbase/api/v3/brokerage`): the reader of
//! Coinbase's replies. What the desk sends is described by the rows compiled from Coinbase's
//! OpenAPI document and written by [`crate::encode`].

use crate::json::{parse_object, JsonObject};
use crate::tree::{parse_json_node, slice_datetime_fields, DateTimeGrammar, Node, SliceStep};
use crate::{PullReference, Refusal, SubjectKey};

/// Grammar identifier.
pub const GRAMMAR: &str = "coinbase/api/v3/brokerage";
pub const WALLET_GRAMMAR: &str = "coinbase/api/v2";

/// Documented product_type filter on `/api/v3/brokerage/market/products`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProductType {
    Spot,
    Future,
}

impl ProductType {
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
/// copy (`apis` in `rows/sources/<origin>.json`) is held to it by `codec`'s catalog test.
pub const DATE_TIME_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
    (
        &[
            SliceStep::Key(b"accounts"),
            SliceStep::EachElement,
            SliceStep::Key(b"updated_at"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[SliceStep::Key(b"account"), SliceStep::Key(b"updated_at")],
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
            SliceStep::Key(b"order"),
            SliceStep::Key(b"last_update_time"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"fills"),
            SliceStep::EachElement,
            SliceStep::Key(b"trade_time"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
];

/// Project one Coinbase Advanced Trade REST v3 JSON body directly into [`Node`], with
/// [`DATE_TIME_PATHS`] sliced.
pub fn project_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, DATE_TIME_PATHS)?;
    Ok(node)
}

pub const WALLET_DATE_TIME_PATHS: &[(&[SliceStep], DateTimeGrammar)] = &[
    (
        &[
            SliceStep::Key(b"data"),
            SliceStep::EachElement,
            SliceStep::Key(b"created_at"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
    (
        &[
            SliceStep::Key(b"data"),
            SliceStep::EachElement,
            SliceStep::Key(b"updated_at"),
        ],
        DateTimeGrammar::Rfc3339,
    ),
];

pub fn project_wallet_node(bytes: &[u8]) -> Result<Node, Refusal> {
    let mut node = parse_json_node(bytes)?;
    slice_datetime_fields(&mut node, WALLET_DATE_TIME_PATHS)?;
    Ok(node)
}
