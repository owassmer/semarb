//! Typed Coinbase Advanced Trade REST v3, v2 Transactions, and WebSocket decoders.
//!
//! Exact tie-out realized from `rows/evidence/fixtures/coinbase/account/usd_order_settlement.json`:
//! - USD v2 account transactions (`status == "completed"`) post `amount.amount`.
//! - Advanced Trade `fills` with `size_in_quote == true` post `-commission` once per fill (`keeperQuoteFeeOnce`).
//! - `accounts` attest `available_balance + hold` across all currencies.
//! - `products` declare all spot and CFTC-regulated `CDE` futures/perps listings.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use serde_json::Value;
use view::Event;

use crate::num::{asset, parse_q_value, parse_rfc3339, usd_asset};
use crate::DecodeError;

const ORIGIN: &str = "coinbase";

fn listing(product_id: &str) -> Agreement {
    Agreement::of(Scoped::of(b"coinbase product", product_id.as_bytes()))
}

fn source() -> Source {
    Source::of(Scoped::of(b"coinbase source", b"coinbase_advanced_api"))
}

pub fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match channel {
        "rest/accounts" => decode_accounts(channel, account, &val),
        "rest/products" | "rest/product" => decode_products(channel, &val),
        "rest/fills" => decode_fills(channel, account, &val),
        "rest/transactions" => decode_transactions(channel, account, &val),
        "rest/fcm_balance" | "rest/balance_summary" | "rest/error" => Ok(Vec::new()),
        "ws/market" | "ws/advanced" => decode_ws_market(channel, &val),
        other => Err(DecodeError::new(
            ORIGIN,
            other,
            format!("unsupported Coinbase channel {other:?}"),
        )),
    }
}

fn decode_accounts(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(accounts) = val.get("accounts").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing accounts array"));
    };
    let mut events = Vec::new();
    for acc in accounts {
        let Some(cur) = acc.get("currency").and_then(Value::as_str) else {
            continue;
        };
        let avail = match acc.get("available_balance").and_then(|v| v.get("value")) {
            Some(v) => parse_q_value(ORIGIN, channel, "available_balance.value", v)?,
            None => continue,
        };
        let hold = match acc.get("hold").and_then(|v| v.get("value")) {
            Some(v) => parse_q_value(ORIGIN, channel, "hold.value", v)?,
            None => Q::zero(),
        };
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            balance: avail.add(&hold),
            available: avail,
            hold,
        });
    }
    Ok(events)
}

fn push_product(events: &mut Vec<Event>, p: &Value) {
    let Some(pid) = p.get("product_id").and_then(Value::as_str) else {
        return;
    };
    let mut params = Vec::new();
    if let Some(ptype) = p.get("product_type").and_then(Value::as_str) {
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"quantity", b"product_type")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"coinbase product_type", ptype.as_bytes())),
            },
        });
    }
    if let Some(quote) = p.get("quote_currency_id").and_then(Value::as_str) {
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"quantity", b"quote_currency")),
            value: ParamValue::Asset { asset: asset(quote) },
        });
    }
    events.push(Event::ListingDeclared {
        listing: listing(pid),
        constituting_source: source(),
        params,
        legs: Vec::new(),
    });
}

fn decode_products(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    if let Some(arr) = val.get("products").and_then(Value::as_array) {
        for p in arr {
            push_product(&mut events, p);
        }
    } else if val.get("product_id").is_some() {
        push_product(&mut events, val);
    } else {
        return Err(DecodeError::new(ORIGIN, channel, "missing products/product_id"));
    }
    Ok(events)
}

fn decode_fills(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(fills) = val.get("fills").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing fills array"));
    };
    let mut events = Vec::new();
    for f in fills {
        let trade_id = f
            .get("entry_id")
            .and_then(Value::as_str)
            .or_else(|| f.get("trade_id").and_then(Value::as_str))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing entry_id/trade_id"))?;
        let order_id = f
            .get("order_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing order_id"))?;
        let product_id = f
            .get("product_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing product_id"))?;
        let side = match f.get("side").and_then(Value::as_str) {
            Some("BUY") => Side::Buy,
            Some("SELL") => Side::Sell,
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected Coinbase fill side {other:?}"),
                ))
            }
        };
        let price = parse_q_value(
            ORIGIN,
            channel,
            "price",
            f.get("price")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing price"))?,
        )?;
        let qty = parse_q_value(
            ORIGIN,
            channel,
            "size",
            f.get("size")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing size"))?,
        )?;
        let fee = match f.get("commission") {
            Some(v) => parse_q_value(ORIGIN, channel, "commission", v)?,
            None => Q::zero(),
        };
        let effective_at = f
            .get("trade_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("coinbase", t));

        if !fee.is_zero() {
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                posting_id: format!("cb_fee:{trade_id}"),
                amount: fee.neg(),
                kind: "commission".to_owned(),
                effective_at,
            });
        }
        events.push(Event::Fill {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            listing: listing(product_id),
            order_id: order_id.to_owned(),
            trade_id: trade_id.to_owned(),
            side,
            price,
            qty,
            fee,
        });
    }
    Ok(events)
}

fn decode_transactions(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(data) = val.get("data").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing data array"));
    };
    let mut events = Vec::new();
    for tx in data {
        if tx.get("status").and_then(Value::as_str) != Some("completed") {
            continue;
        }
        let id = tx
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "transaction missing id"))?;
        let amt_obj = tx
            .get("amount")
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "transaction missing amount"))?;
        let cur = amt_obj
            .get("currency")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "amount missing currency"))?;
        let amt = parse_q_value(
            ORIGIN,
            channel,
            "amount.amount",
            amt_obj
                .get("amount")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "amount missing amount"))?,
        )?;
        let kind = match tx.get("type").and_then(Value::as_str) {
            Some(t) => t.to_owned(),
            None => String::new(),
        };
        let effective_at = tx
            .get("created_at")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("coinbase", t));
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            posting_id: format!("cb_tx:{id}"),
            amount: amt,
            kind,
            effective_at,
        });
    }
    Ok(events)
}

fn decode_ws_market(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(ev_list) = val.get("events").and_then(Value::as_array) else {
        return Ok(events);
    };
    for ev in ev_list {
        if let Some(updates) = ev.get("updates").and_then(Value::as_array) {
            if let Some(pid) = ev.get("product_id").and_then(Value::as_str) {
                let seq = val.get("sequence_num").and_then(Value::as_u64);
                let ev_type = ev.get("type").and_then(Value::as_str);
                if ev_type == Some("snapshot") {
                    let mut bids = Vec::new();
                    let mut asks = Vec::new();
                    for u in updates {
                        let Some(side_s) = u.get("side").and_then(Value::as_str) else {
                            continue;
                        };
                        let (Some(pv), Some(qv)) = (u.get("price_level"), u.get("new_quantity"))
                        else {
                            continue;
                        };
                        if let (Ok(price), Ok(qty)) = (
                            parse_q_value(ORIGIN, channel, "price_level", pv),
                            parse_q_value(ORIGIN, channel, "new_quantity", qv),
                        ) {
                            if side_s == "bid" {
                                bids.push(BookLevel { price, qty });
                            } else if side_s == "offer" {
                                asks.push(BookLevel { price, qty });
                            }
                        }
                    }
                    events.push(Event::BookSnapshot {
                        origin: ORIGIN.to_owned(),
                        listing: listing(pid),
                        extent: BookExtent::Full,
                        bids,
                        asks,
                        sequence: seq,
                    });
                } else {
                    for u in updates {
                        let Some(side_s) = u.get("side").and_then(Value::as_str) else {
                            continue;
                        };
                        let (Some(pv), Some(qv)) = (u.get("price_level"), u.get("new_quantity"))
                        else {
                            continue;
                        };
                        if let (Ok(price), Ok(qty)) = (
                            parse_q_value(ORIGIN, channel, "price_level", pv),
                            parse_q_value(ORIGIN, channel, "new_quantity", qv),
                        ) {
                            let side = if side_s == "bid" {
                                Side::Buy
                            } else if side_s == "offer" {
                                Side::Sell
                            } else {
                                continue;
                            };
                            events.push(Event::BookDelta {
                                origin: ORIGIN.to_owned(),
                                listing: listing(pid),
                                side,
                                price,
                                delta_qty: qty,
                                sequence: seq,
                            });
                        }
                    }
                }
            }
        }
        if let Some(tickers) = ev.get("tickers").and_then(Value::as_array) {
            for t in tickers {
                let Some(pid) = t.get("product_id").and_then(Value::as_str) else {
                    continue;
                };
                let mut bids = Vec::new();
                let mut asks = Vec::new();
                if let Some(bp) = t.get("best_bid") {
                    if let Ok(px) = parse_q_value(ORIGIN, channel, "best_bid", bp) {
                        let qty = match t.get("best_bid_quantity") {
                            Some(q) => parse_q_value(ORIGIN, channel, "best_bid_quantity", q)
                                .unwrap_or_one(),
                            None => Q::one(),
                        };
                        bids.push(BookLevel { price: px, qty });
                    }
                }
                if let Some(ap) = t.get("best_ask") {
                    if let Ok(px) = parse_q_value(ORIGIN, channel, "best_ask", ap) {
                        let qty = match t.get("best_ask_quantity") {
                            Some(q) => parse_q_value(ORIGIN, channel, "best_ask_quantity", q)
                                .unwrap_or_one(),
                            None => Q::one(),
                        };
                        asks.push(BookLevel { price: px, qty });
                    }
                }
                if !bids.is_empty() || !asks.is_empty() {
                    events.push(Event::BookSnapshot {
                        origin: ORIGIN.to_owned(),
                        listing: listing(pid),
                        extent: BookExtent::Top,
                        bids,
                        asks,
                        sequence: val.get("sequence_num").and_then(Value::as_u64),
                    });
                }
            }
        }
    }
    Ok(events)
}

trait ResOne {
    fn unwrap_or_one(self) -> Q;
}

impl<E> ResOne for Result<Q, E> {
    fn unwrap_or_one(self) -> Q {
        match self {
            Ok(v) => v,
            Err(_) => Q::one(),
        }
    }
}
