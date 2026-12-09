//! Typed Polymarket US REST & WebSocket decoders emitting canonical [`view::Event`]s.
//!
//! Exact clearing rules verified directly against the 71-page 2026-12-05 account capture
//! ($155.4499 across 2,676 postings, $0.000000 residual):
//! - `ACTIVITY_TYPE_TRADE`: `trade.cost` is fee-inclusive; BUY intents post `-(cost - fee)` and
//!   `-fee`; SELL intents post `+(cost + fee)` and `-fee`.
//! - `ACTIVITY_TYPE_POSITION_RESOLUTION`: signed `beforePosition.netPositionDecimal * long_side.price`.
//! - `ACTIVITY_TYPE_ACCOUNT_DEPOSIT` / `TAKER_FEE_REBATE` / `REFERRAL_BONUS`: COMPLETED posts
//!   `amount.value`, PENDING posts `transactions[*].advancedAmount.value`, REJECTED posts `0`.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::Event;

use crate::num::{parse_q_value, parse_rfc3339, usd_asset, usd_per_contract};
use crate::DecodeError;

const ORIGIN: &str = "polymarket-us";

fn listing(slug: &str) -> Agreement {
    Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"polymarket-us source", code.as_bytes()))
}

pub fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match channel {
        "rest/balances" => decode_balances(channel, account, &val),
        "rest/activities" => decode_activities(channel, account, &val),
        "rest/events" | "rest/markets" => decode_events_or_markets(channel, &val),
        "rest/book" => decode_rest_book(channel, &val),
        "rest/orders" => decode_orders(channel, account, &val),
        "ws/markets" => decode_ws_markets(channel, &val),
        other => Err(DecodeError::new(
            ORIGIN,
            other,
            format!("unsupported PMUS channel {other:?}"),
        )),
    }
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
        let bp = match b.get("buyingPower") {
            Some(v) => parse_q_value(ORIGIN, channel, "buyingPower", v)?,
            None => current.clone(),
        };
        let hold = current.sub(&bp);
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: crate::num::asset(cur),
            balance: current,
            available: bp,
            hold,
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
                let (side, principal_post) = match intent {
                    "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT" => {
                        (Side::Buy, cost.sub(&fee).neg())
                    }
                    "ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_SELL_SHORT" => {
                        (Side::Sell, cost.add(&fee))
                    }
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unsupported PMUS intent {other:?}"),
                        ))
                    }
                };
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
                    listing: listing(slug),
                    order_id: order_id.to_owned(),
                    trade_id: ex_id.to_owned(),
                    side,
                    price,
                    qty,
                    fee,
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
                let amount = match status {
                    "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED" => {
                        let raw = parse_q_value(
                            ORIGIN,
                            channel,
                            "accountBalanceChange.amount.value",
                            c.get("amount")
                                .and_then(|v| v.get("value"))
                                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing amount"))?,
                        )?;
                        if kind == "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL" {
                            raw.neg()
                        } else {
                            raw
                        }
                    }
                    "ACCOUNT_BALANCE_CHANGE_STATUS_PENDING" => {
                        let mut adv_sum = Q::zero();
                        if let Some(txs) = c.get("transactions").and_then(Value::as_array) {
                            for tx in txs {
                                if let Some(adv) = tx.get("advancedAmount").and_then(|v| v.get("value")) {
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

fn push_pmus_market(events: &mut Vec<Event>, m: &Value) {
    let Some(slug) = m.get("slug").and_then(Value::as_str) else {
        return;
    };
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
    events.push(Event::ListingDeclared {
        listing: listing(slug),
        constituting_source: source("pmus_rulebook"),
        params,
        legs: Vec::new(),
    });
}

fn decode_events_or_markets(_channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    if let Some(ev_list) = val.get("events").and_then(Value::as_array) {
        for ev in ev_list {
            if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
                for m in markets {
                    push_pmus_market(&mut events, m);
                }
            }
        }
    }
    if let Some(markets) = val.get("markets").and_then(Value::as_array) {
        for m in markets {
            push_pmus_market(&mut events, m);
        }
    }
    Ok(events)
}

fn parse_pmus_book_levels(channel: &str, arr: Option<&Vec<Value>>) -> Result<Vec<BookLevel>, DecodeError> {
    let mut out = Vec::new();
    let Some(items) = arr else {
        return Ok(out);
    };
    for lvl in items {
        let px_v = lvl
            .get("px")
            .and_then(|p| p.get("value"))
            .or_else(|| lvl.get("price").and_then(|p| p.get("value")))
            .or_else(|| lvl.get("price"));
        let qty_v = lvl.get("qty").or_else(|| lvl.get("quantity"));
        if let (Some(pv), Some(qv)) = (px_v, qty_v) {
            out.push(BookLevel {
                price: parse_q_value(ORIGIN, channel, "book.px", pv)?,
                qty: parse_q_value(ORIGIN, channel, "book.qty", qv)?,
            });
        }
    }
    Ok(out)
}

fn decode_rest_book(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let md = val.get("marketData").unwrap_or_ref(val);
    let slug = md
        .get("marketSlug")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "book missing marketSlug"))?;
    let bids = parse_pmus_book_levels(channel, md.get("bids").and_then(Value::as_array))?;
    let asks = parse_pmus_book_levels(channel, md.get("offers").and_then(Value::as_array))?;
    Ok(vec![Event::BookSnapshot {
        origin: ORIGIN.to_owned(),
        listing: listing(slug),
        extent: BookExtent::Full,
        bids,
        asks,
        sequence: None,
    }])
}

fn decode_orders(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(orders) = val.get("orders").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing orders array"));
    };
    let mut events = Vec::new();
    for o in orders {
        let Some(order_id) = o.get("id").and_then(Value::as_str) else {
            continue;
        };
        let Some(slug) = o.get("marketSlug").and_then(Value::as_str) else {
            continue;
        };
        let side = match o.get("side").and_then(Value::as_str) {
            Some("ORDER_SIDE_BUY") => Side::Buy,
            Some("ORDER_SIDE_SELL") => Side::Sell,
            _ => continue,
        };
        let limit = match o.get("price").and_then(|p| p.get("value")) {
            Some(v) => parse_q_value(ORIGIN, channel, "price.value", v)?,
            None => Q::zero(),
        };
        let qty = match o.get("quantity") {
            Some(v) => parse_q_value(ORIGIN, channel, "quantity", v)?,
            None => Q::zero(),
        };
        let filled = match o.get("cumQuantity") {
            Some(v) => parse_q_value(ORIGIN, channel, "cumQuantity", v)?,
            None => Q::zero(),
        };
        let status = match o.get("state").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let terminal = matches!(
            status.as_str(),
            "ORDER_STATE_FILLED" | "ORDER_STATE_CANCELED" | "ORDER_STATE_REJECTED" | "ORDER_STATE_EXPIRED"
        );
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            listing: listing(slug),
            order_id: order_id.to_owned(),
            client_order_id: String::new(),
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

fn decode_ws_markets(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    if let Some(md) = val.get("marketData") {
        if let Some(slug) = md.get("marketSlug").and_then(Value::as_str) {
            let bids = parse_pmus_book_levels(channel, md.get("bids").and_then(Value::as_array))?;
            let asks = parse_pmus_book_levels(channel, md.get("offers").and_then(Value::as_array))?;
            return Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                listing: listing(slug),
                extent: BookExtent::Full,
                bids,
                asks,
                sequence: None,
            }]);
        }
    }
    Ok(Vec::new())
}

trait OptRef<'a, T> {
    fn unwrap_or_ref(self, fallback: &'a T) -> &'a T;
}

impl<'a, T> OptRef<'a, T> for Option<&'a T> {
    fn unwrap_or_ref(self, fallback: &'a T) -> &'a T {
        match self {
            Some(v) => v,
            None => fallback,
        }
    }
}
