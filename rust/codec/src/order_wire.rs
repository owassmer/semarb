//! Outbound wire order-body grammar encoders and decoders (bijection boundary).
//!
//! Strictly separates venue wire syntax (how a venue spells ticker, side, quantity, price, and
//! order envelope on the wire) from economic/fee/contract terms (which live exclusively as
//! declarative data in [`view::View`]). Both [`encode_order_submission`] and [`decode_order_wire`]
//! live here so neither `desk::decide` nor `capture::orders` carries closed venue syntax tables.

use exact::amount::Rounding;
use exact::decimal::{read as read_decimal, Exponents};
use exact::instant::UtcInstant;
use exact::num::{Int, Mag, Part, PosMag, PosQ, Sign, Q};
use exact::schema::{ParamValue, Side};
use serde_json::{json, Value};
use view::{OrderIntent, View};

/// Order time-in-force policy for venue-agnostic outbound order intents.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeInForce {
    ImmediateOrCancel,
    GoodTillCanceled,
    Day,
}

/// Venue-agnostic outbound order intent produced by the decision engine and encoded into a
/// custodian submission JSON envelope strictly via [`encode_order_submission`].
///
/// Preserves original four-way [`OrderIntent`] (`BuyLong`, `SellLong`, `BuyShort`, `SellShort`)
/// rather than collapsing `BuyShort` (buying NO) and `SellLong` (selling YES) into `Side::Sell`.
#[derive(Clone, PartialEq, Eq)]
pub struct OutboundOrderIntent {
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub listing_code: String,
    pub intent: OrderIntent,
    pub qty: Q,
    pub limit_price: Q,
    pub worst_debit: Q,
    pub worst_loss: Q,
    pub time_in_force: TimeInForce,
    pub post_only: bool,
    pub deadline_monotonic_ns: u64,
}

impl OutboundOrderIntent {
    /// YES-normalized book side implied by [`Self::intent`].
    pub const fn side(&self) -> Side {
        self.intent.yes_side()
    }
}

fn format_mag_ascii(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

/// Format a non-negative exact rational `q` rounded UP (`Rounding::Up`) to `decimals` fixed
/// decimal places using pure integer arithmetic (zero floats).
pub fn format_q_decimal_ceil(q: &Q, decimals: u32) -> Result<String, String> {
    if q.is_negative() {
        return Err("format_q_decimal_ceil requires non-negative Q".to_owned());
    }
    let mut scale_u64 = 1u64;
    for _ in 0..decimals {
        scale_u64 = scale_u64
            .checked_mul(10)
            .ok_or_else(|| "decimal scale overflow".to_owned())?;
    }
    let scale_pos = PosMag::from_u64(scale_u64).expect("power of ten != 0");
    let quantum = PosQ::unit_fraction(scale_pos.clone());
    let aligned = Rounding::Up.apply(&quantum, q);
    let scaled_q = aligned.mul(&Q::from_u64(scale_u64));
    let whole_mag = match scaled_q.floored().floor {
        Int::Zero => Mag::zero(),
        Int::Of {
            sign: Sign::Pos,
            mag,
        } => mag.into_mag(),
        Int::Of {
            sign: Sign::Neg, ..
        } => {
            return Err("unexpected negative scaled value".to_owned());
        }
    };
    if decimals == 0 {
        return Ok(format_mag_ascii(&whole_mag));
    }
    let dr = whole_mag.div_rem(&scale_pos);
    let int_part = format_mag_ascii(&dr.quot);
    let frac_raw = format_mag_ascii(&dr.rem);
    let pad = usize::try_from(decimals).expect("decimals fits usize");
    let frac_part = if frac_raw.len() < pad {
        let mut s = String::new();
        for _ in 0..(pad - frac_raw.len()) {
            s.push('0');
        }
        s.push_str(&frac_raw);
        s
    } else {
        frac_raw
    };
    Ok(format!("{int_part}.{frac_part}"))
}

/// Derive the minimum decimal scale `0..=8` needed to express `step` exactly (e.g. `1 -> 0`,
/// `0.01 -> 2`, `0.001 -> 3`, `0.0001 -> 4`, `1e-8 -> 8`).
pub fn decimal_places_for_step(step: &PosQ) -> u32 {
    let mut scale_u64 = 1u64;
    for decimals in 0u32..=8 {
        let prod = step.to_q().mul(&Q::from_u64(scale_u64));
        if matches!(prod.floored().part, Part::Whole) {
            return decimals;
        }
        scale_u64 *= 10;
    }
    8
}

/// Encode a venue-agnostic [`OutboundOrderIntent`] into a canonical custodian submission JSON
/// payload, resolving the venue's allowlisted submit `(method, target)`, quote asset, exact
/// quantity/price/balance decimal scales, and contract metadata directly from [`View`].
pub fn encode_order_submission(
    view: &View,
    intent: &OutboundOrderIntent,
    at: &UtcInstant,
) -> Result<Vec<u8>, String> {
    let (method, target) = view
        .primary_submit_endpoint(&intent.origin, at)
        .ok_or_else(|| {
            format!(
                "no active submit endpoint declared for origin {:?}",
                intent.origin
            )
        })?;
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    let terms = view
        .resolve_venue_terms(
            &intent.origin,
            &intent.account,
            &intent.listing_code,
            None,
            &tags,
            at,
        )
        .map_err(|err| format!("resolve terms for {:?}: {err}", intent.origin))?;
    if !terms.admits_sell
        && matches!(intent.intent, OrderIntent::SellLong | OrderIntent::SellShort)
    {
        return Err("sell_prohibited_by_contract_terms".to_owned());
    }

    let listing = view.resolved_listing_by_code(&intent.origin, &intent.listing_code);
    let asset_code: String = match listing.as_ref().and_then(|l| {
        l.params.iter().find_map(|p| {
            if p.quantity.id().code() == b"quote_currency" {
                if let ParamValue::Asset { asset } = &p.value {
                    return Some(String::from_utf8_lossy(asset.id().code()).into_owned());
                }
            }
            None
        })
    }) {
        Some(a) => a,
        None => "USD".to_owned(),
    };

    let bal_dp = decimal_places_for_step(&terms.balance_grid).max(2);
    let qty_dp = decimal_places_for_step(&terms.least_fill);
    let px_dp = decimal_places_for_step(&terms.price_tick);
    let worst_debit_dec = format_q_decimal_ceil(&intent.worst_debit, bal_dp)?;
    let worst_loss_dec = format_q_decimal_ceil(&intent.worst_loss, bal_dp)?;

    let body: Value = match intent.origin.as_str() {
        "kalshi" => {
            // Kalshi V2 `FixedPointCount` uses 2dp (`"1.00"`) and `FixedPointDollars` uses 4dp.
            let qty_dec = format_q_decimal_ceil(&intent.qty, qty_dp.max(2))?;
            let limit_dec = format_q_decimal_ceil(&intent.limit_price, px_dp.max(4))?;
            let side_str = match intent.side() {
                Side::Buy => "bid",
                Side::Sell => "ask",
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "immediate_or_cancel",
                TimeInForce::GoodTillCanceled | TimeInForce::Day => "good_till_canceled",
            };
            let mut obj = json!({
                "ticker": intent.listing_code,
                "client_order_id": intent.client_order_id,
                "side": side_str,
                "count": qty_dec,
                "price": limit_dec,
                "time_in_force": tif_str,
                "self_trade_prevention_type": "taker_at_cross",
            });
            if intent.post_only {
                obj["post_only"] = json!(true);
            }
            obj
        }
        "polymarket-us" => {
            let qty_dec = format_q_decimal_ceil(&intent.qty, qty_dp.max(2))?;
            let limit_dec = format_q_decimal_ceil(&intent.limit_price, px_dp.max(2))?;
            let intent_str = match intent.intent {
                OrderIntent::BuyLong => "ORDER_INTENT_BUY_LONG",
                OrderIntent::SellLong => "ORDER_INTENT_SELL_LONG",
                OrderIntent::BuyShort => "ORDER_INTENT_BUY_SHORT",
                OrderIntent::SellShort => "ORDER_INTENT_SELL_SHORT",
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
                TimeInForce::GoodTillCanceled | TimeInForce::Day => {
                    "TIME_IN_FORCE_GOOD_TILL_CANCEL"
                }
            };
            json!({
                "marketSlug": intent.listing_code,
                "clientOrderId": intent.client_order_id,
                "intent": intent_str,
                "type": "ORDER_TYPE_LIMIT",
                "quantity": qty_dec,
                "price": { "value": limit_dec, "currency": asset_code },
                "tif": tif_str,
            })
        }
        "coinbase" => {
            let qty_dec = format_q_decimal_ceil(&intent.qty, qty_dp)?;
            let limit_dec = format_q_decimal_ceil(&intent.limit_price, px_dp)?;
            let side_str = match intent.intent {
                OrderIntent::BuyLong => "BUY",
                OrderIntent::SellLong => "SELL",
                OrderIntent::BuyShort | OrderIntent::SellShort => {
                    return Err("unsupported_short_intent_for_origin".to_owned());
                }
            };
            let order_cfg = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => json!({
                    "sor_limit_ioc": {
                        "base_size": qty_dec,
                        "limit_price": limit_dec,
                    }
                }),
                TimeInForce::GoodTillCanceled | TimeInForce::Day => json!({
                    "limit_limit_gtc": {
                        "base_size": qty_dec,
                        "limit_price": limit_dec,
                        "post_only": intent.post_only,
                    }
                }),
            };
            json!({
                "client_order_id": intent.client_order_id,
                "product_id": intent.listing_code,
                "side": side_str,
                "order_configuration": order_cfg,
            })
        }
        "ibkr" => {
            let qty_dec = format_q_decimal_ceil(&intent.qty, qty_dp)?;
            let limit_dec = format_q_decimal_ceil(&intent.limit_price, px_dp)?;
            let action_str = match intent.intent {
                OrderIntent::BuyLong => "BUY",
                OrderIntent::SellLong => "SELL",
                OrderIntent::BuyShort | OrderIntent::SellShort => {
                    return Err("unsupported_short_intent_for_origin".to_owned());
                }
            };
            let tif_str = match intent.time_in_force {
                TimeInForce::ImmediateOrCancel => "IOC",
                TimeInForce::GoodTillCanceled => "GTC",
                TimeInForce::Day => "DAY",
            };
            let mut con_id: Option<i64> = None;
            if let Some(q) =
                view.listing_param_scalar(&intent.origin, &intent.listing_code, b"con_id")
            {
                if let Int::Of {
                    sign: Sign::Pos,
                    mag,
                } = q.floored().floor
                {
                    if let Mag::Small { value } = mag.into_mag() {
                        if let Ok(v) = i64::try_from(value) {
                            con_id = Some(v);
                        }
                    }
                }
            }
            let exchange = listing.as_ref().and_then(|l| {
                l.params.iter().find_map(|p| {
                    if p.quantity.id().code() == b"exchange" {
                        if let ParamValue::Quantity { quantity } = &p.value {
                            return Some(
                                String::from_utf8_lossy(quantity.id().code()).into_owned(),
                            );
                        }
                    }
                    None
                })
            });
            let sec_type = listing.as_ref().and_then(|l| {
                l.params.iter().find_map(|p| {
                    if p.quantity.id().code() == b"sec_type" {
                        if let ParamValue::Quantity { quantity } = &p.value {
                            return Some(
                                String::from_utf8_lossy(quantity.id().code()).into_owned(),
                            );
                        }
                    }
                    None
                })
            });
            let mut contract = json!({
                "local_symbol": intent.listing_code,
                "currency": asset_code,
            });
            if let Some(cid) = con_id {
                contract["con_id"] = json!(cid);
            }
            if let Some(exch) = exchange {
                contract["exchange"] = json!(exch);
            }
            if let Some(st) = sec_type {
                contract["sec_type"] = json!(st);
            }
            json!({
                "contract": contract,
                "action": action_str,
                "order_type": "LMT",
                "total_quantity": qty_dec,
                "limit_price": limit_dec,
                "tif": tif_str,
                "account": intent.account,
                "order_ref": intent.client_order_id,
            })
        }
        other => {
            return Err(format!(
                "wire order encoder not declared for origin {other:?}"
            ));
        }
    };

    let envelope = json!({
        "client_order_id": intent.client_order_id,
        "origin": intent.origin,
        "method": method,
        "target": target,
        "asset": asset_code,
        "worst_debit": worst_debit_dec,
        "worst_loss": worst_loss_dec,
        "deadline_monotonic_ns": intent.deadline_monotonic_ns,
        "body": body,
    });
    serde_json::to_vec(&envelope).map_err(|err| format!("json encode: {err}"))
}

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
    pub intent: OrderIntent,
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

/// Decode an outbound wire order JSON body for `origin` into a venue-agnostic [`DecodedOrderWire`].
/// Refuses market orders with unbounded cash exposure, conflicting quantity/price fields, and
/// origins whose wire order format has not been declared.
pub fn decode_order_wire(
    origin: &str,
    body: &Value,
    _view: &View,
) -> Result<DecodedOrderWire, &'static str> {
    let Some(obj) = body.as_object() else {
        return Err("missing_order_body");
    };
    let api_tags = vec![("order_entry".to_owned(), "api".to_owned())];
    match origin {
        "kalshi" => {
            // Live Kalshi V2 `CreateOrderV2Request` (`POST /trade-api/v2/portfolio/events/orders`):
            // required: `ticker`, `side` (`"bid"` | `"ask"`), `count`, `price` (YES dollars),
            // `time_in_force`, `self_trade_prevention_type`. Legacy v1 `/portfolio/orders` fields
            // (`action`, `count_fp`, `yes_price_dollars`) are no longer accepted (410 Gone).
            let ticker = obj
                .get("ticker")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or("missing_order_ticker")?;
            let exact_side = match obj.get("side").and_then(Value::as_str) {
                Some("bid") => Side::Buy,
                Some("ask") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let qty = obj
                .get("count")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = obj
                .get("price")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_price")?;
            if !limit_price.is_positive() {
                return Err("invalid_order_body_price");
            }
            let is_v2_amend = obj
                .get("updated_client_order_id")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty());
            if !is_v2_amend {
                match obj.get("time_in_force").and_then(Value::as_str) {
                    Some("good_till_canceled" | "immediate_or_cancel" | "fill_or_kill") => {}
                    _ => return Err("invalid_order_time_in_force"),
                }
                match obj
                    .get("self_trade_prevention_type")
                    .and_then(Value::as_str)
                {
                    Some("taker_at_cross" | "maker") => {}
                    _ => return Err("invalid_order_stp"),
                }
            }
            Ok(DecodedOrderWire {
                listing_code: ticker.to_owned(),
                side: exact_side,
                intent: OrderIntent::from_two_way_side(exact_side),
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
            // PMUS `order.price` is always the YES (long) price; preserve exact 4-way intent:
            // - BUY_LONG  => Side::Buy  (outlay `price`, opens long YES)
            // - SELL_LONG => Side::Sell (sells YES; short-YES worst debit `full_payout - price`)
            // - BUY_SHORT => Side::Sell (outlay `full_payout - price`, opens long NO)
            // - SELL_SHORT => Side::Buy (sells NO)
            let order_intent = match obj
                .get("intent")
                .and_then(Value::as_str)
                .or_else(|| obj.get("side").and_then(Value::as_str))
            {
                Some("ORDER_INTENT_BUY_LONG" | "BUY" | "buy") => OrderIntent::BuyLong,
                Some("ORDER_INTENT_SELL_LONG" | "SELL" | "sell") => OrderIntent::SellLong,
                Some("ORDER_INTENT_BUY_SHORT") => OrderIntent::BuyShort,
                Some("ORDER_INTENT_SELL_SHORT") => OrderIntent::SellShort,
                _ => return Err("invalid_order_body_side"),
            };
            let exact_side = order_intent.yes_side();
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
                .and_then(|p| {
                    p.get("value")
                        .and_then(read_json_q)
                        .or_else(|| read_json_q(p))
                })
                .ok_or("invalid_order_body_price")?;
            Ok(DecodedOrderWire {
                listing_code: slug.to_owned(),
                side: exact_side,
                intent: order_intent,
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
                    intent: OrderIntent::from_two_way_side(side),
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
                    intent: OrderIntent::from_two_way_side(side),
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
                    intent: OrderIntent::from_two_way_side(side),
                    qty: OrderQtyWire::QuoteBuy { quote_size },
                    tags: api_tags,
                })
            } else {
                Err("invalid_order_body_bounds")
            }
        }
        "ibkr" => {
            // IBKR TWS `PlaceOrder` JSON grammar mirroring `PlaceOrderRequest.proto` (`Contract` +
            // `Order`): required `contract` (`local_symbol` or `symbol`), `action` (`"BUY"`|`"SELL"`),
            // `order_type` (`"LMT"`; `"MKT"` refused as unbounded), `total_quantity`, `limit_price`,
            // and `tif`.
            let order_type = obj
                .get("order_type")
                .and_then(Value::as_str)
                .ok_or("invalid_order_body_config")?;
            if order_type == "MKT" {
                return Err("market_order_unbounded");
            }
            if order_type != "LMT" {
                return Err("invalid_order_body_config");
            }
            let tif = obj
                .get("tif")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or("invalid_order_time_in_force")?;
            if !matches!(tif, "DAY" | "GTC" | "IOC" | "FOK") {
                return Err("invalid_order_time_in_force");
            }
            let side = match obj.get("action").and_then(Value::as_str) {
                Some("BUY") => Side::Buy,
                Some("SELL") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let contract = obj
                .get("contract")
                .and_then(Value::as_object)
                .ok_or("missing_order_contract")?;
            let listing_code = contract
                .get("local_symbol")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .or_else(|| {
                    contract
                        .get("symbol")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                })
                .ok_or("missing_order_ticker")?;
            let qty = obj
                .get("total_quantity")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit_price = obj
                .get("limit_price")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_price")?;
            if !limit_price.is_positive() {
                return Err("invalid_order_body_price");
            }
            let mut tags = api_tags;
            if let Some(exch) = contract
                .get("exchange")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                tags.push(("exchange".to_owned(), exch.to_owned()));
            }
            if let Some(st) = contract
                .get("sec_type")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                tags.push(("sec_type".to_owned(), st.to_owned()));
            }
            Ok(DecodedOrderWire {
                listing_code: listing_code.to_owned(),
                side,
                intent: OrderIntent::from_two_way_side(side),
                qty: OrderQtyWire::ContractsAtLimit {
                    qty,
                    limit_price,
                    max_fill_price: None,
                },
                tags,
            })
        }
        _ => Err("unsupported_order_origin"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Quantity, Scoped, Source};
    use exact::schema::Param;
    use std::path::Path;
    use view::{Event, Stamp};

    fn parse_q(s: &str) -> Q {
        read_decimal(s.as_bytes(), Exponents::None).expect("valid Q")
    }

    #[test]
    fn encode_order_submission_roundtrips_through_decode_order_wire_across_all_4_venues() {
        let mut view = View::new();
        let sources_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let zero = Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        };
        for ev in crate::terms::load_venue_terms_dir(&sources_dir).expect("load 4 venues") {
            view.apply(0, zero, &ev);
        }

        // Declare one listing per venue (kalshi, polymarket-us, coinbase, ibkr).
        let mut setup = [
            // Kalshi
            Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi series", b"KXRT")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"fee_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"fee_type", b"quadratic")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"fee_multiplier")),
                        value: ParamValue::Scalar { value: Q::one() },
                    },
                ],
            },
            Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi event", b"KXRT-EV")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"series")),
                    value: ParamValue::Agreement {
                        agreement: Agreement::of(Scoped::of(b"kalshi series", b"KXRT")),
                    },
                }],
            },
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"kalshi", b"KXRT-1")),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"event")),
                        value: ParamValue::Agreement {
                            agreement: Agreement::of(Scoped::of(b"kalshi event", b"KXRT-EV")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"full_payout")),
                        value: ParamValue::Scalar { value: Q::one() },
                    },
                ],
                legs: Vec::new(),
            },
            // PMUS
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"polymarket-us", b"pm-rt-1")),
                constituting_source: Source::of(Scoped::of(b"polymarket-us", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"product_kind")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"product_kind", b"straight")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"least_fill")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                ],
                legs: Vec::new(),
            },
            // Coinbase private account fee tier (stored strictly in AccountTerms)
            Event::AccountTerms {
                origin: "coinbase".to_owned(),
                account: "cb-acct".to_owned(),
                scope: Agreement::of(Scoped::of(b"account", b"terms")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"taker_fee_rate")),
                    value: ParamValue::Scalar {
                        value: parse_q("0.009"),
                    },
                }],
            },
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"coinbase product", b"BTC-USD")),
                constituting_source: Source::of(Scoped::of(b"coinbase", b"test")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"product_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"product_type", b"SPOT")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.01"),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"least_fill")),
                        value: ParamValue::Scalar {
                            value: parse_q("0.0001"),
                        },
                    },
                ],
                legs: Vec::new(),
            },
            // IBKR FORECASTX
            Event::ListingDeclared {
                listing: Agreement::of(Scoped::of(b"ibkr", b"CFBTC_12102616_46000_YES")),
                constituting_source: Source::of(Scoped::of(b"ibkr", b"tws")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"con_id")),
                        value: ParamValue::Scalar {
                            value: Q::from_u64(953_724_979),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"exchange", b"FORECASTX")),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"sec_type")),
                        value: ParamValue::Quantity {
                            quantity: Quantity::of(Scoped::of(b"sec_type", b"OPT")),
                        },
                    },
                ],
                legs: Vec::new(),
            },
        ];
        for (idx, ev) in setup.iter_mut().enumerate() {
            if let Event::ListingDeclared { params, .. } = ev {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
                    value: ParamValue::Asset {
                        asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                });
            }
            let cut = u64::try_from(idx + 1).expect("u64");
            view.apply(
                cut,
                Stamp {
                    wall_ns: 1_796_880_000_000_000_000 + cut * 1_000_000,
                    monotonic_ns: cut * 1_000_000,
                },
                ev,
            );
        }
        let at = crate::num::parse_rfc3339("test", "2026-12-10T07:00:00Z").expect("utc");

        let cases = [
            (
                "kalshi",
                "k-acct",
                "KXRT-1",
                OrderIntent::SellLong,
                "2.00",
                "0.45",
                "1.15",
                "POST",
                "/trade-api/v2/portfolio/events/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::BuyLong,
                "5.00",
                "0.40",
                "2.10",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::BuyShort,
                "3.00",
                "0.40",
                "1.90",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::SellLong,
                "3.00",
                "0.40",
                "1.90",
                "POST",
                "/v1/orders",
            ),
            (
                "polymarket-us",
                "p-acct",
                "pm-rt-1",
                OrderIntent::SellShort,
                "3.00",
                "0.40",
                "1.30",
                "POST",
                "/v1/orders",
            ),
            (
                "coinbase",
                "cb-acct",
                "BTC-USD",
                OrderIntent::BuyLong,
                "0.0100",
                "1000.00",
                "10.09",
                "POST",
                "/api/v3/brokerage/orders",
            ),
            (
                "ibkr",
                "DUR426496",
                "CFBTC_12102616_46000_YES",
                OrderIntent::BuyLong,
                "1",
                "0.01",
                "0.02",
                "TWS",
                "PlaceOrder",
            ),
        ];
        for (origin, acct, code, order_intent, qty_s, px_s, debit_s, exp_m, exp_t) in cases {
            let intent = OutboundOrderIntent {
                origin: origin.to_owned(),
                account: acct.to_owned(),
                client_order_id: format!("rt-{origin}-{order_intent:?}"),
                listing_code: code.to_owned(),
                intent: order_intent,
                qty: parse_q(qty_s),
                limit_price: parse_q(px_s),
                worst_debit: parse_q(debit_s),
                worst_loss: parse_q(debit_s),
                time_in_force: TimeInForce::Day,
                post_only: false,
                deadline_monotonic_ns: 9_999_999,
            };
            let raw = encode_order_submission(&view, &intent, &at).expect("encode");
            let env: Value = serde_json::from_slice(&raw).expect("json");
            assert_eq!(env["method"], exp_m);
            assert_eq!(env["target"], exp_t);
            let decoded = decode_order_wire(origin, &env["body"], &view).expect("decode roundtrip");
            assert_eq!(decoded.listing_code, code);
            assert_eq!(
                decoded.intent, order_intent,
                "{origin} 4-way intent round-trip mismatch"
            );
            assert!(
                decoded.side == order_intent.yes_side(),
                "{origin} side round-trip mismatch"
            );
            if origin == "polymarket-us" && order_intent == OrderIntent::BuyShort {
                assert_eq!(env["body"]["intent"], "ORDER_INTENT_BUY_SHORT");
            }
            if origin == "polymarket-us" && order_intent == OrderIntent::SellLong {
                assert_eq!(env["body"]["intent"], "ORDER_INTENT_SELL_LONG");
            }
            let OrderQtyWire::ContractsAtLimit {
                qty, limit_price, ..
            } = decoded.qty
            else {
                panic!("expected ContractsAtLimit");
            };
            assert!(qty == intent.qty, "{origin} qty round-trip mismatch");
            assert!(
                limit_price == intent.limit_price,
                "{origin} price round-trip mismatch"
            );
        }

        // Direct SELL on FORECASTX MUST be refused cleanly by encoder (`admits_sell = false`)!
        let bad_sell = OutboundOrderIntent {
            origin: "ibkr".to_owned(),
            account: "DUR426496".to_owned(),
            client_order_id: "rt-ibkr-sell".to_owned(),
            listing_code: "CFBTC_12102616_46000_YES".to_owned(),
            intent: OrderIntent::SellLong,
            qty: Q::one(),
            limit_price: parse_q("0.50"),
            worst_debit: parse_q("0.51"),
            worst_loss: parse_q("0.51"),
            time_in_force: TimeInForce::Day,
            post_only: false,
            deadline_monotonic_ns: 9_999_999,
        };
        assert_eq!(
            encode_order_submission(&view, &bad_sell, &at),
            Err("sell_prohibited_by_contract_terms".to_owned())
        );
    }
}
