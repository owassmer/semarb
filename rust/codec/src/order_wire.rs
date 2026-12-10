//! Outbound wire order-body grammar decoders.
//!
//! Strictly separates venue wire syntax (how a venue spells ticker, side, quantity, and price on
//! the wire) from economic/fee/contract terms (which live exclusively as declarative data in
//! [`view::View`]). Adding a new venue (e.g. IBKR) adds its wire grammar here and its terms in
//! `rows/sources/<venue>.json` without touching the order gate, scanner, or exact kernel.

use exact::decimal::{read as read_decimal, Exponents};
use exact::num::{PosMag, Sign, Q};
use exact::schema::Side;
use serde_json::Value;
use view::View;

/// Quantity and price specification decoded from an outbound wire order body.
#[derive(Clone, PartialEq, Eq)]
pub enum OrderQtyWire {
    /// Contract or base-asset quantity at an explicit limit price (plus optional upper fill price
    /// cap on linear sells).
    ContractsAtLimit {
        qty: Q,
        limit_price: Q,
        max_fill_price: Option<Q>,
    },
    /// Quote-denominated buy order (`quote_size` in quote currency).
    QuoteBuy { quote_size: Q },
}

/// Venue-agnostic order intent decoded strictly from a venue's wire JSON payload.
#[derive(Clone, PartialEq, Eq)]
pub struct DecodedOrderWire {
    pub listing_code: String,
    pub side: Side,
    pub qty: OrderQtyWire,
    /// Order-channel context tags (e.g. `("order_entry", "api")`).
    pub tags: Vec<(String, String)>,
}

fn read_json_q(val: &Value) -> Option<Q> {
    match val {
        Value::String(s) => read_decimal(s.as_bytes(), Exponents::None),
        Value::Number(n) => read_decimal(n.to_string().as_bytes(), Exponents::None),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => None,
    }
}

fn q_ratio_pos(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
}

/// Decode an outbound wire order JSON body for `origin` into a venue-agnostic [`DecodedOrderWire`].
/// Refuses market orders with unbounded cash exposure, conflicting quantity/price fields, and
/// origins whose wire order format has not been declared.
pub fn decode_order_wire(
    origin: &str,
    body: &Value,
    view: &View,
) -> Result<DecodedOrderWire, &'static str> {
    let Some(obj) = body.as_object() else {
        return Err("missing_order_body");
    };
    let api_tags = vec![("order_entry".to_owned(), "api".to_owned())];
    match origin {
        "kalshi" => {
            if let Some(order_type) = obj.get("type").and_then(Value::as_str) {
                if !order_type.eq_ignore_ascii_case("limit") {
                    return Err("market_order_unbounded");
                }
            }
            let action = obj
                .get("action")
                .and_then(Value::as_str)
                .ok_or("invalid_order_body_action")?;
            let side_str = obj
                .get("side")
                .and_then(Value::as_str)
                .ok_or("invalid_order_body_side")?;
            let exact_side = match action {
                "buy" => Side::Buy,
                "sell" => Side::Sell,
                _ => return Err("invalid_order_body_action"),
            };
            let qty_fp = obj.get("count_fp").and_then(read_json_q);
            let qty_int = obj.get("count").and_then(read_json_q);
            let qty = match (qty_fp, qty_int) {
                (Some(a), Some(b)) => {
                    if a != b {
                        return Err("conflicting_order_qty");
                    }
                    a
                }
                (Some(a), None) => a,
                (None, Some(b)) => b,
                (None, None) => return Err("invalid_order_body_qty"),
            };
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let ticker = obj
                .get("ticker")
                .and_then(Value::as_str)
                .ok_or("missing_order_ticker")?;
            let full_payout = view
                .listing_full_payout(origin, ticker)
                .ok_or("missing_listing_terms")?;
            let yes_px = obj
                .get("yes_price_dollars")
                .and_then(read_json_q)
                .or_else(|| {
                    obj.get("yes_price")
                        .and_then(Value::as_u64)
                        .map(|c| q_ratio_pos(c, 100))
                });
            let no_px = obj
                .get("no_price_dollars")
                .and_then(read_json_q)
                .or_else(|| {
                    obj.get("no_price")
                        .and_then(Value::as_u64)
                        .map(|c| q_ratio_pos(c, 100))
                });
            if let (Some(y), Some(n)) = (&yes_px, &no_px) {
                if y.add(n) != full_payout {
                    return Err("conflicting_order_price");
                }
            }
            let limit_price = match side_str {
                "yes" => yes_px
                    .or_else(|| no_px.map(|p| full_payout.sub(&p)))
                    .ok_or("invalid_order_body_price")?,
                "no" => no_px
                    .or_else(|| yes_px.map(|p| full_payout.sub(&p)))
                    .ok_or("invalid_order_body_price")?,
                _ => return Err("invalid_order_body_side"),
            };
            Ok(DecodedOrderWire {
                listing_code: ticker.to_owned(),
                side: exact_side,
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags: api_tags,
            })
        }
        "polymarket-us" => {
            if matches!(
                obj.get("type").and_then(Value::as_str),
                Some("market" | "MARKET" | "ORDER_TYPE_MARKET")
            ) {
                return Err("market_order_unbounded");
            }
            // PMUS `order.price` is always the YES (long) price:
            // - BUY_LONG / SELL_SHORT => Side::Buy (outlay `price`)
            // - SELL_LONG / BUY_SHORT => Side::Sell (outlay `full_payout - price`)
            let exact_side = match obj
                .get("intent")
                .and_then(Value::as_str)
                .or_else(|| obj.get("side").and_then(Value::as_str))
            {
                Some("ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_SHORT" | "BUY" | "buy") => {
                    Side::Buy
                }
                Some("ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_BUY_SHORT" | "SELL" | "sell") => {
                    Side::Sell
                }
                _ => return Err("invalid_order_body_side"),
            };
            let slug = obj
                .get("marketSlug")
                .and_then(Value::as_str)
                .ok_or("missing_order_market_slug")?;
            let qty = obj
                .get("quantity")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = obj
                .get("price")
                .and_then(|p| p.get("value").and_then(read_json_q).or_else(|| read_json_q(p)))
                .ok_or("invalid_order_body_price")?;
            Ok(DecodedOrderWire {
                listing_code: slug.to_owned(),
                side: exact_side,
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags: api_tags,
            })
        }
        "coinbase" => {
            let side = match obj.get("side").and_then(Value::as_str) {
                Some("BUY") => Side::Buy,
                Some("SELL") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let cfg = obj
                .get("order_configuration")
                .and_then(Value::as_object)
                .ok_or("invalid_order_body_config")?;
            let (cfg_kind, inner) = cfg
                .iter()
                .find_map(|(k, v)| v.as_object().map(|o| (k.as_str(), o)))
                .ok_or("invalid_order_body_config")?;
            let product_id = obj
                .get("product_id")
                .and_then(Value::as_str)
                .ok_or("missing_order_product_id")?;
            if cfg_kind.split('_').any(|tok| tok == "market") {
                if !matches!(side, Side::Buy) {
                    return Err("market_order_unbounded");
                }
                let Some(quote_size) = inner.get("quote_size").and_then(read_json_q) else {
                    return Err("market_order_unbounded");
                };
                return Ok(DecodedOrderWire {
                    listing_code: product_id.to_owned(),
                    side,
                    qty: OrderQtyWire::QuoteBuy { quote_size },
                    tags: api_tags,
                });
            }
            if let (Some(base), Some(px)) = (
                inner.get("base_size").and_then(read_json_q),
                inner.get("limit_price").and_then(read_json_q),
            ) {
                let max_fill_price = match obj.get("max_fill_price") {
                    None | Some(Value::Null) => None,
                    Some(val) => Some(read_json_q(val).ok_or("invalid_order_body_price")?),
                };
                Ok(DecodedOrderWire {
                    listing_code: product_id.to_owned(),
                    side,
                    qty: OrderQtyWire::ContractsAtLimit {
                        qty: base,
                        limit_price: px,
                        max_fill_price,
                    },
                    tags: api_tags,
                })
            } else if let Some(quote_size) = inner.get("quote_size").and_then(read_json_q) {
                if !matches!(side, Side::Buy) {
                    return Err("invalid_order_body_bounds");
                }
                Ok(DecodedOrderWire {
                    listing_code: product_id.to_owned(),
                    side,
                    qty: OrderQtyWire::QuoteBuy { quote_size },
                    tags: api_tags,
                })
            } else {
                Err("invalid_order_body_bounds")
            }
        }
        _ => Err("unsupported_order_origin"),
    }
}
