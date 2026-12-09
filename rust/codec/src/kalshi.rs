//! Typed Kalshi REST v2 & WebSocket v2 decoders emitting canonical [`view::Event`]s.
//!
//! Exact clearing rules realized directly from Kalshi's OpenAPI/AsyncAPI specs and rulebook:
//! - Every fill on `outcome_side == "yes"` debits `-(count * yes_price)` and on `"no"` debits
//!   `-(count * no_price)`, plus `-fee_cost`.
//! - Every settlement posts `revenue_dollars` PLUS pair redemption `min(yes_count_fp, no_count_fp)`
//!   ($1 per matched YES+NO pair), plus constitutive `Event::Determination` when `value_dollars` is
//!   stated.
//! - Applied deposits post `amount_cents / 100`.
//! - Dual-socket WS `orderbook_snapshot` / `orderbook_delta` carry exact `seq` for union dedup.

use exact::name::{Agreement, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::Event;

use crate::num::{
    cents_to_q, parse_q_str, parse_q_value, parse_rfc3339, pure_unit, unix_secs_instant, usd_asset,
    usd_per_contract,
};
use crate::DecodeError;

const ORIGIN: &str = "kalshi";

fn listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"kalshi source", code.as_bytes()))
}

fn q_min(a: &Q, b: &Q) -> Q {
    if a.sub(b).is_negative() {
        a.clone()
    } else {
        b.clone()
    }
}

/// Decode one Kalshi REST or WebSocket JSON payload by exact channel name.
pub fn decode(channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match channel {
        "rest/balance" => decode_balance(channel, account, &val),
        "rest/fills" => decode_fills(channel, account, &val),
        "rest/settlements" => decode_settlements(channel, account, &val),
        "rest/deposits" => decode_deposits(channel, account, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "rest/markets" | "rest/events" => decode_markets_or_events(channel, &val),
        "rest/series" => decode_series(channel, &val),
        "ws/v2" => decode_ws(channel, &val),
        other => Err(DecodeError::new(
            ORIGIN,
            other,
            format!("unsupported Kalshi channel {other:?}"),
        )),
    }
}

fn decode_balance(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let bal = if let Some(s) = val.get("balance_dollars").and_then(Value::as_str) {
        parse_q_str(ORIGIN, channel, "balance_dollars", s)?
    } else if let Some(c) = val.get("balance").and_then(Value::as_i64) {
        cents_to_q(c)
    } else {
        return Err(DecodeError::new(ORIGIN, channel, "missing balance"));
    };
    Ok(vec![Event::BalanceAttested {
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        asset: usd_asset(),
        balance: bal.clone(),
        available: bal,
        hold: Q::zero(),
    }])
}

fn decode_deposits(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(deposits) = val.get("deposits").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing deposits array"));
    };
    for dep in deposits {
        if dep.get("status").and_then(Value::as_str) != Some("applied") {
            continue;
        }
        let id = dep
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "deposit missing id"))?;
        let cents = dep
            .get("amount_cents")
            .and_then(Value::as_i64)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "deposit missing amount_cents"))?;
        let effective_at = dep
            .get("finalized_ts")
            .and_then(Value::as_i64)
            .map(|ts| unix_secs_instant("kalshi", ts));
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("dep:{id}"),
            amount: cents_to_q(cents),
            kind: "deposit".to_owned(),
            effective_at,
        });
    }
    Ok(events)
}

fn decode_fills(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(fills) = val.get("fills").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing fills array"));
    };
    for f in fills {
        let fill_id = f
            .get("fill_id")
            .and_then(Value::as_str)
            .or_else(|| f.get("trade_id").and_then(Value::as_str))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing fill_id"))?;
        let order_id = f
            .get("order_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing order_id"))?;
        let ticker = f
            .get("market_ticker")
            .and_then(Value::as_str)
            .or_else(|| f.get("ticker").and_then(Value::as_str))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing ticker"))?;
        let outcome_side = f
            .get("outcome_side")
            .and_then(Value::as_str)
            .or_else(|| f.get("side").and_then(Value::as_str))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing outcome_side"))?;
        let qty = if let Some(fp) = f.get("count_fp") {
            parse_q_value(ORIGIN, channel, "count_fp", fp)?
        } else if let Some(c) = f.get("count") {
            parse_q_value(ORIGIN, channel, "count", c)?
        } else {
            return Err(DecodeError::new(ORIGIN, channel, "fill missing count"));
        };
        let (side, px_field) = match outcome_side {
            "yes" => (Side::Buy, "yes_price_dollars"),
            "no" => (Side::Sell, "no_price_dollars"),
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unknown outcome_side {other:?}"),
                ))
            }
        };
        let px_val = f
            .get(px_field)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("fill missing {px_field}")))?;
        let price = parse_q_value(ORIGIN, channel, px_field, px_val)?;
        let fee = match f.get("fee_cost") {
            Some(v) => parse_q_value(ORIGIN, channel, "fee_cost", v)?,
            None => Q::zero(),
        };
        let effective_at = f
            .get("ts")
            .and_then(Value::as_i64)
            .map(|ts| unix_secs_instant("kalshi", ts));

        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("fill_p:{fill_id}"),
            amount: qty.mul(&price).neg(),
            kind: "fill_principal".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("fill_f:{fill_id}"),
            amount: fee.neg(),
            kind: "fill_fee".to_owned(),
            effective_at,
        });
        events.push(Event::Fill {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            listing: listing(ticker),
            order_id: order_id.to_owned(),
            trade_id: fill_id.to_owned(),
            side,
            price,
            qty,
            fee,
        });
    }
    Ok(events)
}

fn decode_settlements(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(settlements) = val.get("settlements").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing settlements array"));
    };
    for s in settlements {
        let ticker = s
            .get("ticker")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "settlement missing ticker"))?;
        let revenue = match s.get("revenue_dollars") {
            Some(v) => parse_q_value(ORIGIN, channel, "revenue_dollars", v)?,
            None => match s.get("revenue").and_then(Value::as_i64) {
                Some(c) => cents_to_q(c),
                None => return Err(DecodeError::new(ORIGIN, channel, "settlement missing revenue")),
            },
        };
        let yes_cnt = match s.get("yes_count_fp") {
            Some(v) => parse_q_value(ORIGIN, channel, "yes_count_fp", v)?,
            None => Q::zero(),
        };
        let no_cnt = match s.get("no_count_fp") {
            Some(v) => parse_q_value(ORIGIN, channel, "no_count_fp", v)?,
            None => Q::zero(),
        };
        let effective_at = s
            .get("settled_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("kalshi", t));

        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("settle:{ticker}"),
            amount: revenue,
            kind: "settlement_revenue".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("pair:{ticker}"),
            amount: q_min(&yes_cnt, &no_cnt),
            kind: "pair_redemption".to_owned(),
            effective_at,
        });

        if let Some(val_dollars) = s.get("value_dollars") {
            if !val_dollars.is_null() {
                let payout = parse_q_value(ORIGIN, channel, "value_dollars", val_dollars)?;
                let label = match s.get("market_result").and_then(Value::as_str) {
                    Some(r) => r.to_owned(),
                    None => String::new(),
                };
                events.push(Event::Determination {
                    listing: listing(ticker),
                    value: payout,
                    unit: usd_per_contract(),
                    basis: None,
                    label,
                    preliminary: false,
                });
            }
        }
    }
    Ok(events)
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
            .get("order_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing order_id"))?;
        let client_order_id = match o.get("client_order_id").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let ticker = o
            .get("ticker")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing ticker"))?;
        let side = match o.get("side").and_then(Value::as_str) {
            Some("yes") => Side::Buy,
            Some("no") => Side::Sell,
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected order side {other:?}"),
                ))
            }
        };
        let limit_field = match side {
            Side::Buy => "yes_price_dollars",
            Side::Sell => "no_price_dollars",
        };
        let limit = match o.get(limit_field) {
            Some(v) => parse_q_value(ORIGIN, channel, limit_field, v)?,
            None => Q::zero(),
        };
        let qty = match o.get("initial_count_fp") {
            Some(v) => parse_q_value(ORIGIN, channel, "initial_count_fp", v)?,
            None => Q::zero(),
        };
        let filled = match o.get("fill_count_fp") {
            Some(v) => parse_q_value(ORIGIN, channel, "fill_count_fp", v)?,
            None => Q::zero(),
        };
        let status = match o.get("status").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let terminal = matches!(status.as_str(), "canceled" | "executed");
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            listing: listing(ticker),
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

fn term_param(field: &[u8], value: ParamValue) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(b"term", field)),
        value,
    }
}

fn push_market(
    events: &mut Vec<Event>,
    m: &Value,
    event_ticker_opt: Option<&str>,
    mutually_exclusive: Option<bool>,
) {
    let Some(ticker) = m.get("ticker").and_then(Value::as_str) else {
        return;
    };
    let mut params = Vec::new();
    if let Some(ev) = event_ticker_opt.or_else(|| m.get("event_ticker").and_then(Value::as_str)) {
        params.push(term_param(
            b"event",
            ParamValue::Agreement {
                agreement: Agreement::of(Scoped::of(b"kalshi event", ev.as_bytes())),
            },
        ));
    }
    if let Some(me) = mutually_exclusive {
        params.push(term_param(
            b"mutually_exclusive",
            ParamValue::Flag { value: me },
        ));
    }
    if let Some(mt) = m.get("market_type").and_then(Value::as_str) {
        params.push(term_param(
            b"market type",
            ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi market type", mt.as_bytes())),
            },
        ));
    }
    if let Some(sb) = m.get("settlement_bounds_type").and_then(Value::as_str) {
        params.push(term_param(
            b"settlement bounds",
            ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi settlement bounds", sb.as_bytes())),
            },
        ));
    }
    if let Some(strike_type) = m.get("strike_type").and_then(Value::as_str) {
        params.push(term_param(
            b"strike type",
            ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi strike type", strike_type.as_bytes())),
            },
        ));
    }
    if let Some(floor) = m.get("floor_strike") {
        if let Ok(q) = parse_q_value(ORIGIN, "rest/markets", "floor_strike", floor) {
            params.push(term_param(b"floor strike", ParamValue::Scalar { value: q }));
        }
    }
    if let Some(cap) = m.get("cap_strike") {
        if let Ok(q) = parse_q_value(ORIGIN, "rest/markets", "cap_strike", cap) {
            params.push(term_param(b"cap strike", ParamValue::Scalar { value: q }));
        }
    }
    if let Some(notional) = m.get("notional_value_dollars") {
        if let Ok(q) = parse_q_value(ORIGIN, "rest/markets", "notional_value_dollars", notional) {
            params.push(term_param(
                b"notional value",
                ParamValue::Scalar { value: q },
            ));
        }
    }
    if let Some(rules_p) = m.get("rules_primary").and_then(Value::as_str) {
        if !rules_p.is_empty() {
            params.push(term_param(
                b"primary rules",
                ParamValue::Inline {
                    source: Source::of(Scoped::of(b"kalshi rules_primary", ticker.as_bytes())),
                    text: Text::from_bytes(rules_p.as_bytes()),
                },
            ));
        }
    }
    if let Some(rules_s) = m.get("rules_secondary").and_then(Value::as_str) {
        if !rules_s.is_empty() {
            params.push(term_param(
                b"secondary rules",
                ParamValue::Inline {
                    source: Source::of(Scoped::of(b"kalshi rules_secondary", ticker.as_bytes())),
                    text: Text::from_bytes(rules_s.as_bytes()),
                },
            ));
        }
    }
    events.push(Event::ListingDeclared {
        listing: listing(ticker),
        constituting_source: source("kalshi_rulebook"),
        params,
        legs: Vec::new(),
    });
}

fn decode_markets_or_events(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    if let Some(markets) = val.get("markets").and_then(Value::as_array) {
        for m in markets {
            push_market(&mut events, m, None, None);
        }
    }
    if let Some(ev_list) = val.get("events").and_then(Value::as_array) {
        for ev in ev_list {
            let ev_ticker = ev.get("event_ticker").and_then(Value::as_str);
            let me = ev.get("mutually_exclusive").and_then(Value::as_bool);
            if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
                for m in markets {
                    push_market(&mut events, m, ev_ticker, me);
                }
            }
        }
    }
    if let Some(single) = val.get("market") {
        push_market(&mut events, single, None, None);
    }
    if events.is_empty() && val.get("markets").is_none() && val.get("events").is_none() && val.get("market").is_none() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing markets/events/market key",
        ));
    }
    Ok(events)
}

fn decode_series(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(series_list) = val.get("series").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing series array"));
    };
    for s in series_list {
        let Some(ticker) = s.get("ticker").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        if let Some(url) = s.get("contract_terms_url").and_then(Value::as_str) {
            if !url.is_empty() {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"quantity", b"contract_terms_url")),
                    value: ParamValue::Source {
                        source: Source::of(Scoped::of(b"url", url.as_bytes())),
                    },
                });
            }
        }
        if let Some(url) = s.get("contract_url").and_then(Value::as_str) {
            if !url.is_empty() {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"quantity", b"contract_url")),
                    value: ParamValue::Source {
                        source: Source::of(Scoped::of(b"url", url.as_bytes())),
                    },
                });
            }
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi series", ticker.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn parse_kalshi_levels(
    channel: &str,
    arr: Option<&Vec<Value>>,
    invert_from_one: bool,
) -> Result<Vec<BookLevel>, DecodeError> {
    let mut out = Vec::new();
    let Some(items) = arr else {
        return Ok(out);
    };
    for pair in items {
        let Some(tuple) = pair.as_array() else {
            continue;
        };
        if tuple.len() < 2 {
            continue;
        }
        let raw_px = parse_q_value(ORIGIN, channel, "level.price", &tuple[0])?;
        let px = if invert_from_one {
            Q::one().sub(&raw_px)
        } else {
            raw_px
        };
        let qty = parse_q_value(ORIGIN, channel, "level.qty", &tuple[1])?;
        out.push(BookLevel { price: px, qty });
    }
    Ok(out)
}

fn decode_ws(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let msg_type = val
        .get("type")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "WS message missing type"))?;
    let seq = val.get("seq").and_then(Value::as_u64);
    let msg = val.get("msg");

    match msg_type {
        "orderbook_snapshot" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "snapshot missing market_ticker"))?;
            let bids = parse_kalshi_levels(
                channel,
                m.get("yes_dollars_fp")
                    .or_else(|| m.get("yes_dollars"))
                    .and_then(Value::as_array),
                false,
            )?;
            let asks = parse_kalshi_levels(
                channel,
                m.get("no_dollars_fp")
                    .or_else(|| m.get("no_dollars"))
                    .and_then(Value::as_array),
                true,
            )?;
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                extent: BookExtent::Full,
                bids,
                asks,
                sequence: seq,
            }])
        }
        "orderbook_delta" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "delta missing market_ticker"))?;
            let side_str = m
                .get("side")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "delta missing side"))?;
            let px_val = m
                .get("price_dollars")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "delta missing price_dollars"))?;
            let raw_px = parse_q_value(ORIGIN, channel, "price_dollars", px_val)?;
            let delta_val = m
                .get("delta_fp")
                .or_else(|| m.get("delta"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "delta missing delta_fp"))?;
            let delta_qty = parse_q_value(ORIGIN, channel, "delta_fp", delta_val)?;
            let (side, price) = match side_str {
                "yes" => (Side::Buy, raw_px),
                "no" => (Side::Sell, Q::one().sub(&raw_px)),
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unknown delta side {other:?}"),
                    ))
                }
            };
            Ok(vec![Event::BookDelta {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side,
                price,
                delta_qty,
                sequence: seq,
            }])
        }
        "ticker" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ticker missing market_ticker"))?;
            let mut bids = Vec::new();
            let mut asks = Vec::new();
            if let Some(yb) = m.get("yes_bid_dollars") {
                if let Ok(px) = parse_q_value(ORIGIN, channel, "yes_bid_dollars", yb) {
                    bids.push(BookLevel {
                        price: px,
                        qty: Q::one(),
                    });
                }
            }
            if let Some(ya) = m.get("yes_ask_dollars") {
                if let Ok(px) = parse_q_value(ORIGIN, channel, "yes_ask_dollars", ya) {
                    asks.push(BookLevel {
                        price: px,
                        qty: Q::one(),
                    });
                }
            }
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: seq,
            }])
        }
        "trade" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "trade missing market_ticker"))?;
            let px_val = m
                .get("yes_price_dollars")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "trade missing yes_price_dollars"))?;
            let price = parse_q_value(ORIGIN, channel, "yes_price_dollars", px_val)?;
            let qty_val = m
                .get("count_fp")
                .or_else(|| m.get("count"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "trade missing count"))?;
            let qty = parse_q_value(ORIGIN, channel, "count", qty_val)?;
            let trade_id = match m.get("trade_id").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => String::new(),
            };
            let side = match m.get("taker_side").and_then(Value::as_str) {
                Some("yes") => Some(Side::Buy),
                Some("no") => Some(Side::Sell),
                _ => None,
            };
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side,
                price,
                qty,
                trade_id,
            }])
        }
        "market_lifecycle_v2" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let event_type = match m.get("event_type").and_then(Value::as_str) {
                Some(t) => t,
                None => return Ok(Vec::new()),
            };
            if event_type == "determined" || event_type == "settled" {
                let ticker = m
                    .get("market_ticker")
                    .and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "lifecycle missing ticker"))?;
                if let Some(sv) = m.get("settlement_value_dollars") {
                    if !sv.is_null() {
                        let payout = parse_q_value(ORIGIN, channel, "settlement_value_dollars", sv)?;
                        let label = match m.get("result").and_then(Value::as_str) {
                            Some(r) => r.to_owned(),
                            None => String::new(),
                        };
                        return Ok(vec![Event::Determination {
                            listing: listing(ticker),
                            value: payout,
                            unit: usd_per_contract(),
                            basis: None,
                            label,
                            preliminary: event_type == "determined",
                        }]);
                    }
                }
            }
            Ok(Vec::new())
        }
        "cfbenchmarks_value" | "cfbenchmarks_value_5hz" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let index = m
                .get("index_id")
                .and_then(Value::as_str)
                .or_else(|| m.get("symbol").and_then(Value::as_str))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing index_id"))?;
            let val_field = m
                .get("value")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing value"))?;
            let value = parse_q_value(ORIGIN, channel, "cfb.value", val_field)?;
            let valid_at = m
                .get("ts")
                .and_then(Value::as_i64)
                .map(|ts| unix_secs_instant("cfbenchmarks", ts));
            Ok(vec![Event::Report {
                party: Party::of(Scoped::of(b"party", b"cfbenchmarks")),
                quantity: Quantity::of(Scoped::of(b"cfbenchmarks", index.as_bytes())),
                period: String::new(),
                value,
                unit: pure_unit(),
                valid_at,
            }])
        }
        "subscribed" | "unsubscribed" | "ok" | "error" => Ok(Vec::new()),
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled Kalshi WS type {other:?}"),
        )),
    }
}
