//! Typed Polymarket US REST & WebSocket decoders emitting canonical [`view::Event`]s.
//!
//! Exact clearing rules verified directly against the 71-page 2026-12-05 account capture
//! ($155.4499 across 2,676 postings, $0.000000 residual):
//! - `ACTIVITY_TYPE_TRADE`: `trade.cost` is fee-inclusive; BUY intents (`BUY_LONG`, `BUY_SHORT`)
//!   debit `-(cost - fee)` and `-fee`; SELL intents (`SELL_LONG`, `SELL_SHORT`) credit
//!   `+(cost + fee)` and debit `-fee`. Order/fill YES-direction is `BUY_LONG | SELL_SHORT => Buy`
//!   and `SELL_LONG | BUY_SHORT => Sell` (matching wire `order.side`).
//! - `ACTIVITY_TYPE_POSITION_RESOLUTION`: signed `beforePosition.netPositionDecimal * long_side.price`.
//! - `ACTIVITY_TYPE_ACCOUNT_DEPOSIT` / `WITHDRAWAL` / `TAKER_FEE_REBATE` / `REFERRAL_BONUS`:
//!   COMPLETED posts signed `amount.value`, PENDING posts signed `advancedAmount.value`, REJECTED
//!   posts `0`.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::{Event, PositionFact};

use crate::num::{parse_q_value, parse_rfc3339, usd_asset, usd_per_contract};
use crate::DecodeError;

const ORIGIN: &str = "polymarket-us";

fn listing(slug: &str) -> Agreement {
    Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"polymarket-us source", code.as_bytes()))
}

pub fn decode(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match channel {
        "rest/balances" => decode_balances(channel, account, &val),
        "rest/activities" => decode_activities(channel, account, &val),
        "rest/positions" => decode_positions(channel, account, &val),
        "rest/events" | "rest/markets" => decode_events_or_markets(channel, &val),
        "rest/book" => decode_rest_book(channel, stream_id, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "ws/markets" => decode_ws_markets(channel, stream_id, &val),
        other => Err(DecodeError::new(
            ORIGIN,
            other,
            format!("unsupported PMUS channel {other:?}"),
        )),
    }
}

/// Per-position attestations are facts of each page. A terminal page alone is deliberately not
/// promoted to a complete inventory: acquisition must establish the entire pagination scope.
fn decode_positions(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let positions = val.get("positions").and_then(Value::as_object)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing positions map"))?;
    let mut events = Vec::new();
    for (slug, position) in positions {
        let raw = position.get("netPositionDecimal")
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing netPositionDecimal"))?;
        events.push(Event::PositionEvidence {
            origin: ORIGIN.to_owned(), account: account.to_owned(),
            fact: PositionFact::Attestation {
                listing: listing(slug),
                quantity: parse_q_value(ORIGIN, channel, "netPositionDecimal", raw)?,
            },
        });
    }
    Ok(events)
}

fn decode_balances(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(balances) = val.get("balances").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing balances array"));
    };
    let mut events = Vec::new();
    for b in balances {
        let cur = b
            .get("currency")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "balance missing currency"))?;
        let current = parse_q_value(
            ORIGIN,
            channel,
            "currentBalance",
            b.get("currentBalance")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing currentBalance"))?,
        )?;
        let (available, hold) = match b.get("buyingPower") {
            Some(v) if !v.is_null() => {
                let bp = parse_q_value(ORIGIN, channel, "buyingPower", v)?;
                let h = current.sub(&bp);
                (Some(bp), Some(h))
            }
            _ => (None, None),
        };
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: crate::num::asset(cur),
            total_cash: Some(current),
            available,
            hold,
            net_liquidation: None,
        });
    }
    Ok(events)
}

fn decode_activities(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(activities) = val.get("activities").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing activities array"));
    };
    let mut events = Vec::new();
    for a in activities {
        let kind = a
            .get("type")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "activity missing type"))?;
        match kind {
            "ACTIVITY_TYPE_TRADE" => {
                let tr = a
                    .get("trade")
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing trade"))?;
                let is_agg = tr
                    .get("isAggressor")
                    .and_then(Value::as_bool)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing isAggressor"))?;
                let (ex_key, side_key) = if is_agg {
                    ("aggressorExecution", "aggressor")
                } else {
                    ("passiveExecution", "passive")
                };
                let ex = tr
                    .get(ex_key)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("missing {ex_key}")))?;
                let ex_id = ex
                    .get("id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing execution id"))?;
                let order_id = ex
                    .get("order")
                    .and_then(|o| o.get("id"))
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing order id"))?;
                let slug = tr
                    .get("marketSlug")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing marketSlug"))?;
                let intent = tr
                    .get(side_key)
                    .and_then(|s| s.get("intent"))
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing intent"))?;
                let cost = parse_q_value(
                    ORIGIN,
                    channel,
                    "trade.cost.value",
                    tr.get("cost")
                        .and_then(|c| c.get("value"))
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing trade.cost"))?,
                )?;
                let fee = parse_q_value(
                    ORIGIN,
                    channel,
                    "commissionNotionalCollected.value",
                    ex.get("commissionNotionalCollected")
                        .and_then(|c| c.get("value"))
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing commission"))?,
                )?;
                let price = parse_q_value(
                    ORIGIN,
                    channel,
                    "trade.price.value",
                    tr.get("price")
                        .and_then(|p| p.get("value"))
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing trade.price"))?,
                )?;
                let qty = parse_q_value(
                    ORIGIN,
                    channel,
                    "trade.qtyDecimal",
                    tr.get("qtyDecimal")
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing qtyDecimal"))?,
                )?;
                let effective_at = ex
                    .get("transactTime")
                    .and_then(Value::as_str)
                    .and_then(|t| parse_rfc3339("polymarket-us", t));
                // BUY_LONG -> long YES (Side::Buy), debits -(cost - fee);
                // BUY_SHORT -> short YES / long NO (Side::Sell), debits -(cost - fee);
                // SELL_LONG -> sell YES (Side::Sell), credits +(cost + fee);
                // SELL_SHORT -> cover short YES (Side::Buy), credits +(cost + fee).
                let (side, principal_post) = match intent {
                    "ORDER_INTENT_BUY_LONG" => (Side::Buy, cost.sub(&fee).neg()),
                    "ORDER_INTENT_BUY_SHORT" => (Side::Sell, cost.sub(&fee).neg()),
                    "ORDER_INTENT_SELL_LONG" => (Side::Sell, cost.add(&fee)),
                    "ORDER_INTENT_SELL_SHORT" => (Side::Buy, cost.add(&fee)),
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unsupported PMUS intent {other:?}"),
                        ))
                    }
                };
                if let Some(mkt) = tr.get("market").filter(|m| m.is_object()) {
                    if mkt.get("slug").and_then(Value::as_str).is_some() {
                        push_pmus_market(channel, &mut events, mkt)?;
                    }
                }
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("trade_p:{ex_id}"),
                    amount: principal_post,
                    kind: "trade_principal".to_owned(),
                    effective_at: effective_at.clone(),
                });
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("trade_f:{ex_id}"),
                    amount: fee.neg(),
                    kind: "trade_fee".to_owned(),
                    effective_at,
                });
                events.push(Event::Fill {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    listing: listing(slug),
                    order_id: order_id.to_owned(),
                    trade_id: ex_id.to_owned(),
                    side,
                    price,
                    qty: qty.clone(),
                    fee,
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(), account: account.to_owned(),
                    fact: PositionFact::Posting {
                        listing: listing(slug), posting_id: format!("position:{ex_id}"),
                        quantity: match side { Side::Buy => qty, Side::Sell => qty.neg() },
                    },
                });
            }
            "ACTIVITY_TYPE_POSITION_RESOLUTION" => {
                let pr = a
                    .get("positionResolution")
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing positionResolution"))?;
                let slug = pr
                    .get("marketSlug")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing marketSlug"))?;
                let before = pr
                    .get("beforePosition")
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing beforePosition"))?;
                let net_val = before
                    .get("netPositionDecimal")
                    .or_else(|| before.get("netPosition"))
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing netPositionDecimal"))?;
                let net = parse_q_value(ORIGIN, channel, "netPositionDecimal", net_val)?;
                let sides = pr
                    .get("market")
                    .and_then(|m| m.get("marketSides"))
                    .and_then(Value::as_array)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing marketSides"))?;
                let long_side = sides
                    .iter()
                    .find(|s| s.get("long").and_then(Value::as_bool) == Some(true))
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing long marketSide"))?;
                let yes_px = parse_q_value(
                    ORIGIN,
                    channel,
                    "marketSides.price",
                    long_side
                        .get("price")
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing side price"))?,
                )?;
                let effective_at = before
                    .get("updateTime")
                    .and_then(Value::as_str)
                    .and_then(|t| parse_rfc3339("polymarket-us", t));
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("res:{slug}"),
                    amount: net.mul(&yes_px),
                    kind: "position_resolution".to_owned(),
                    effective_at,
                });
                events.push(Event::Determination {
                    listing: listing(slug),
                    value: yes_px,
                    unit: usd_per_contract(),
                    basis: None,
                    label: "resolved".to_owned(),
                    preliminary: false,
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(), account: account.to_owned(),
                    fact: PositionFact::Posting {
                        listing: listing(slug), posting_id: format!("resolution:{slug}"),
                        quantity: net.neg(),
                    },
                });
            }
            "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
            | "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL"
            | "ACTIVITY_TYPE_TAKER_FEE_REBATE"
            | "ACTIVITY_TYPE_REFERRAL_BONUS" => {
                let c = a.get("accountBalanceChange").ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "missing accountBalanceChange")
                })?;
                let tx_id = c
                    .get("transactionId")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing transactionId"))?;
                let status = c
                    .get("status")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing status"))?;
                let effective_at = c
                    .get("updateTime")
                    .and_then(Value::as_str)
                    .and_then(|t| parse_rfc3339("polymarket-us", t));
                let raw_amount = match status {
                    "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED" => parse_q_value(
                        ORIGIN,
                        channel,
                        "accountBalanceChange.amount.value",
                        c.get("amount")
                            .and_then(|v| v.get("value"))
                            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing amount"))?,
                    )?,
                    "ACCOUNT_BALANCE_CHANGE_STATUS_PENDING" => {
                        let mut adv_sum = Q::zero();
                        if let Some(txs) = c.get("transactions").and_then(Value::as_array) {
                            for tx in txs {
                                if let Some(adv) =
                                    tx.get("advancedAmount").and_then(|v| v.get("value"))
                                {
                                    if !adv.is_null() {
                                        adv_sum = adv_sum.add(&parse_q_value(
                                            ORIGIN,
                                            channel,
                                            "advancedAmount.value",
                                            adv,
                                        )?);
                                    }
                                }
                            }
                        }
                        adv_sum
                    }
                    "ACCOUNT_BALANCE_CHANGE_STATUS_REJECTED" => Q::zero(),
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unsupported balance change status {other:?}"),
                        ))
                    }
                };
                let amount = if kind == "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL" {
                    raw_amount.neg()
                } else {
                    raw_amount
                };
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("abc:{tx_id}"),
                    amount,
                    kind: kind.to_owned(),
                    effective_at,
                });
            }
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unsupported PMUS activity type {other:?}"),
                ))
            }
        }
    }
    Ok(events)
}

fn push_pmus_market(channel: &str, events: &mut Vec<Event>, m: &Value) -> Result<(), DecodeError> {
    let slug = m
        .get("slug")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "market missing slug"))?;
    let mut params = Vec::new();
    if let Some(desc) = m.get("description").and_then(Value::as_str) {
        if !desc.is_empty() {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"quantity", b"description")),
                value: ParamValue::Inline {
                    source: Source::of(Scoped::of(b"polymarket-us description", slug.as_bytes())),
                    text: Text::from_bytes(desc.as_bytes()),
                },
            });
        }
    }
    if let Some(url) = m.get("contractTermsUrl").and_then(Value::as_str) {
        if !url.is_empty() {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"quantity", b"contract_terms_url")),
                value: ParamValue::Source {
                    source: Source::of(Scoped::of(b"url", url.as_bytes())),
                },
            });
        }
    }
    if let Some(tick) = m.get("orderPriceMinTickSize").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "orderPriceMinTickSize", tick)?;
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"price_tick")),
            value: ParamValue::Scalar { value: q },
        });
    }
    if let Some(min_qty) = m.get("minimumTradeQty").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "minimumTradeQty", min_qty)?;
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"least_fill")),
            value: ParamValue::Scalar { value: q },
        });
    }
    if let Some(fc) = m.get("feeCoefficient").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "feeCoefficient", fc)?;
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"fee_coefficient")),
            value: ParamValue::Scalar { value: q },
        });
    }
    let is_combo = m
        .get("legs")
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty());
    let product_kind: &[u8] = if is_combo { b"combo" } else { b"straight" };
    params.push(Param {
        quantity: Quantity::of(Scoped::of(b"term", b"product_kind")),
        value: ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"polymarket-us product kind", product_kind)),
        },
    });
    events.push(Event::ListingDeclared {
        listing: listing(slug),
        constituting_source: source("pmus_rulebook"),
        params,
        legs: Vec::new(),
    });
    Ok(())
}

fn decode_events_or_markets(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let mut recognized = false;
    if let Some(ev_list) = val.get("events").and_then(Value::as_array) {
        recognized = true;
        for ev in ev_list {
            if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
                for m in markets {
                    push_pmus_market(channel, &mut events, m)?;
                }
            }
        }
    }
    if let Some(markets) = val.get("markets").and_then(Value::as_array) {
        recognized = true;
        for m in markets {
            push_pmus_market(channel, &mut events, m)?;
        }
    }
    if let Some(single) = val.get("market") {
        recognized = true;
        push_pmus_market(channel, &mut events, single)?;
    }
    if !recognized {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing events/markets/market key",
        ));
    }
    Ok(events)
}

fn parse_pmus_book_levels(
    channel: &str,
    arr: Option<&Vec<Value>>,
) -> Result<Vec<BookLevel>, DecodeError> {
    let mut out = Vec::new();
    let Some(items) = arr else {
        return Ok(out);
    };
    for lvl in items {
        let px_v = lvl
            .get("px")
            .and_then(|p| p.get("value"))
            .or_else(|| lvl.get("price").and_then(|p| p.get("value")))
            .or_else(|| lvl.get("price"))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "PMUS book level missing price"))?;
        let qty_v = lvl
            .get("qty")
            .or_else(|| lvl.get("quantity"))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "PMUS book level missing qty"))?;
        out.push(BookLevel {
            price: parse_q_value(ORIGIN, channel, "book.px", px_v)?,
            qty: parse_q_value(ORIGIN, channel, "book.qty", qty_v)?,
        });
    }
    Ok(out)
}

fn decode_rest_book(
    channel: &str,
    stream_id: u64,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let md = match val.get("marketData") {
        Some(v) => v,
        None => val,
    };
    let slug = md
        .get("marketSlug")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "book missing marketSlug"))?;
    let bids = parse_pmus_book_levels(channel, md.get("bids").and_then(Value::as_array))?;
    let asks = parse_pmus_book_levels(channel, md.get("offers").and_then(Value::as_array))?;
    Ok(vec![Event::BookSnapshot {
        origin: ORIGIN.to_owned(),
        stream_id,
        listing: listing(slug),
        extent: BookExtent::Full,
        bids,
        asks,
        sequence: None,
    }])
}

fn decode_orders(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut list: Vec<&Value> = Vec::new();
    if let Some(arr) = val.get("orders").and_then(Value::as_array) {
        for item in arr {
            list.push(item);
        }
    } else if let Some(single) = val.get("order") {
        list.push(single);
    } else {
        return Err(DecodeError::new(ORIGIN, channel, "missing order/orders"));
    }
    let mut events = Vec::new();
    for o in list {
        let order_id = o
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing id"))?;
        let slug = o
            .get("marketSlug")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing marketSlug"))?;
        let side = match o.get("intent").and_then(Value::as_str) {
            Some("ORDER_INTENT_BUY_LONG") | Some("ORDER_INTENT_SELL_SHORT") => Side::Buy,
            Some("ORDER_INTENT_SELL_LONG") | Some("ORDER_INTENT_BUY_SHORT") => Side::Sell,
            Some(other) => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected PMUS order intent {other:?}"),
                ))
            }
            None => match o.get("side").and_then(Value::as_str) {
                Some("ORDER_SIDE_BUY") => Side::Buy,
                Some("ORDER_SIDE_SELL") => Side::Sell,
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected PMUS order side {other:?}"),
                    ))
                }
            },
        };
        let limit = parse_q_value(
            ORIGIN,
            channel,
            "price.value",
            o.get("price")
                .and_then(|p| p.get("value"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing price.value"))?,
        )?;
        let qty = parse_q_value(
            ORIGIN,
            channel,
            "quantity",
            o.get("quantity")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing quantity"))?,
        )?;
        let filled = match o.get("cumQuantity") {
            Some(v) if !v.is_null() => Some(parse_q_value(ORIGIN, channel, "cumQuantity", v)?),
            _ => None,
        };
        let client_order_id = match o
            .get("clientOrderId")
            .or_else(|| o.get("client_order_id"))
            .and_then(Value::as_str)
        {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let status = o
            .get("state")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing state"))?
            .to_owned();
        let terminal = matches!(
            status.as_str(),
            "ORDER_STATE_FILLED"
                | "ORDER_STATE_CANCELED"
                | "ORDER_STATE_REJECTED"
                | "ORDER_STATE_EXPIRED"
        );
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(slug),
            order_id: order_id.to_owned(),
            client_order_id,
            side,
            limit,
            qty,
            filled,
            terminal,
            status,
        });
    }
    Ok(events)
}

fn decode_ws_markets(
    channel: &str,
    stream_id: u64,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    if let Some(md) = val.get("marketData") {
        let slug = md
            .get("marketSlug")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "marketData missing marketSlug"))?;
        let bids = parse_pmus_book_levels(channel, md.get("bids").and_then(Value::as_array))?;
        let asks = parse_pmus_book_levels(channel, md.get("offers").and_then(Value::as_array))?;
        let seq = md
            .get("sequence")
            .or_else(|| val.get("sequence"))
            .and_then(Value::as_u64);
        return Ok(vec![Event::BookSnapshot {
            origin: ORIGIN.to_owned(),
            stream_id,
            listing: listing(slug),
            extent: BookExtent::Full,
            bids,
            asks,
            sequence: seq,
        }]);
    }
    if let Some(mdl) = val.get("marketDataLite") {
        let slug = mdl
            .get("marketSlug")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "marketDataLite missing marketSlug")
            })?;
        let bids = parse_pmus_book_levels(channel, mdl.get("bids").and_then(Value::as_array))?;
        let asks = parse_pmus_book_levels(channel, mdl.get("offers").and_then(Value::as_array))?;
        return Ok(vec![Event::BookSnapshot {
            origin: ORIGIN.to_owned(),
            stream_id,
            listing: listing(slug),
            extent: BookExtent::Top,
            bids,
            asks,
            sequence: None,
        }]);
    }
    if let Some(tr) = val.get("trade") {
        let slug = tr
            .get("marketSlug")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "WS trade missing marketSlug"))?;
        let px_v = tr
            .get("price")
            .and_then(|p| p.get("value"))
            .or_else(|| tr.get("price"))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "WS trade missing price"))?;
        let qty_v = tr
            .get("quantity")
            .and_then(|q| q.get("value"))
            .or_else(|| tr.get("quantity"))
            .or_else(|| tr.get("qtyDecimal"))
            .or_else(|| tr.get("qty"))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "WS trade missing quantity"))?;
        let price = parse_q_value(ORIGIN, channel, "trade.price", px_v)?;
        let qty = parse_q_value(ORIGIN, channel, "trade.quantity", qty_v)?;
        let trade_id = match tr
            .get("tradeId")
            .or_else(|| tr.get("id"))
            .and_then(Value::as_str)
        {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let side_str = tr
            .get("side")
            .or_else(|| tr.get("taker").and_then(|t| t.get("side")))
            .and_then(Value::as_str);
        let side = match side_str {
            Some("ORDER_SIDE_BUY") | Some("BUY") => Some(Side::Buy),
            Some("ORDER_SIDE_SELL") | Some("SELL") => Some(Side::Sell),
            Some("ORDER_SIDE_UNSPECIFIED") | None => None,
            Some(other) => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected PMUS WS trade side {other:?}"),
                ))
            }
        };
        return Ok(vec![Event::TradePrint {
            origin: ORIGIN.to_owned(),
            listing: listing(slug),
            side,
            price,
            qty,
            trade_id,
        }]);
    }
    if let Some(err) = val.get("error") {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("PMUS WS error frame: {err}"),
        ));
    }
    if val.get("heartbeat").is_some()
        || val.get("subscription").is_some()
        || val.get("subscribed").is_some()
        || val.get("requestId").is_some()
    {
        return Ok(Vec::new());
    }
    Err(DecodeError::new(
        ORIGIN,
        channel,
        format!("unhandled PMUS WS message: {val}"),
    ))
}
