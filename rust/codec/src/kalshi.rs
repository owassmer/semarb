//! Typed Kalshi REST v2 & WebSocket v2 decoders emitting canonical [`view::Event`]s.
//!
//! Exact clearing rules realized directly from Kalshi's OpenAPI/AsyncAPI specs and rulebook:
//! - Every fill on `outcome_side == "yes"` debits `-(count * yes_price)` and on `"no"` debits
//!   `-(count * no_price)`, plus `-fee_cost`.
//! - Every settlement posts `revenue_dollars` PLUS pair redemption `min(yes_count_fp, no_count_fp)`
//!   ($1 per matched YES+NO pair), plus constitutive `Event::Determination` when `value_dollars` is
//!   stated.
//! - Applied deposits post `amount_cents / 100`.
//! - Complete `market -> event -> series -> PDF` provenance chain via `Event::AgreementTerms`.
//! - WS `orderbook_snapshot`/`orderbook_delta` carry exact `(stream_id, seq)`; `ticker` populates
//!   orthogonal `BookExtent::Top` quotes without touching full L2 books; `market_lifecycle_v2`,
//!   `event_lifecycle`, `milestone_updated`, and `cfbenchmarks_value` decode cleanly into typed
//!   domain events.

use exact::name::{Agreement, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::{Event, LevelOp, LevelUpdate, LifecycleKind};

use crate::num::{
    cents_to_q, parse_q_str, parse_q_value, parse_rfc3339, pure_unit, unix_micros_instant,
    unix_millis_instant, unix_secs_instant, usd_asset, usd_per_contract, usd_unit,
};
use crate::DecodeError;

const ORIGIN: &str = "kalshi";

fn listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"kalshi source", code.as_bytes()))
}

/// Decode one Kalshi REST or WebSocket JSON payload by exact channel name.
pub fn decode(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match channel {
        "rest/balance" => decode_balance(channel, account, &val),
        "rest/fills" => decode_fills(channel, account, &val),
        "rest/settlements" => decode_settlements(channel, account, &val),
        "rest/deposits" => decode_deposits(channel, account, &val),
        "rest/withdrawals" => decode_withdrawals(channel, account, &val),
        "rest/credit_history" => decode_credit_history(channel, account, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "rest/markets" | "rest/events" | "rest/event" => decode_markets_or_events(channel, &val),
        "rest/series" => decode_series(channel, &val),
        "ws/v2" => decode_ws(channel, stream_id, &val),
        other => match other.split_once(':') {
            Some(("rest/orderbook", ticker)) if !ticker.is_empty() => {
                decode_rest_orderbook(other, stream_id, ticker, &val)
            }
            _ => Err(DecodeError::new(
                ORIGIN,
                other,
                format!("unsupported Kalshi channel {other:?}"),
            )),
        },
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
    let mut events = vec![Event::BalanceAttested {
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        asset: usd_asset(),
        total_cash: Some(bal.clone()),
        available: Some(bal),
        hold: Some(Q::zero()),
        net_liquidation: None,
    }];
    if let Some(breakdown) = val.get("balance_breakdown").and_then(Value::as_array) {
        for entry in breakdown {
            if let (Some(idx), Some(b_val)) = (
                entry.get("exchange_index").and_then(Value::as_u64),
                entry.get("balance").filter(|v| !v.is_null()),
            ) {
                let shard_bal = parse_q_value(ORIGIN, channel, "balance_breakdown.balance", b_val)?;
                let code = format!("{account}:{idx}");
                events.push(Event::AgreementTerms {
                    agreement: Agreement::of(Scoped::of(b"kalshi shard", code.as_bytes())),
                    params: vec![term_param(
                        b"shard_balance",
                        ParamValue::Scalar { value: shard_bal },
                    )],
                });
            }
        }
    }
    Ok(events)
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
        let fee_cents = dep
            .get("fee_cents")
            .and_then(Value::as_i64)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "deposit missing fee_cents"))?;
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
            effective_at: effective_at.clone(),
        });
        if fee_cents != 0 {
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                posting_id: format!("dep_fee:{id}"),
                amount: cents_to_q(fee_cents).neg(),
                kind: "deposit_fee".to_owned(),
                effective_at,
            });
        }
    }
    Ok(events)
}

fn decode_withdrawals(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(withdrawals) = val.get("withdrawals").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing withdrawals array",
        ));
    };
    for wd in withdrawals {
        if wd.get("status").and_then(Value::as_str) != Some("applied") {
            continue;
        }
        let id = wd
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "withdrawal missing id"))?;
        let amount_cents = wd
            .get("amount_cents")
            .and_then(Value::as_i64)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "withdrawal missing amount_cents"))?;
        let fee_cents = wd
            .get("fee_cents")
            .and_then(Value::as_i64)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "withdrawal missing fee_cents"))?;
        let total_cents = amount_cents
            .checked_add(fee_cents)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "withdrawal cents overflow"))?;
        let effective_at = wd
            .get("finalized_ts")
            .and_then(Value::as_i64)
            .or_else(|| wd.get("created_ts").and_then(Value::as_i64))
            .map(|ts| unix_secs_instant("kalshi", ts));
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("wd:{id}"),
            amount: cents_to_q(total_cents).neg(),
            kind: "withdrawal".to_owned(),
            effective_at,
        });
    }
    Ok(events)
}

fn decode_credit_history(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(credits) = val.get("credits").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing credits array"));
    };
    for cr in credits {
        if cr.get("status").and_then(Value::as_str) != Some("applied") {
            continue;
        }
        let id = cr
            .get("credit_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "credit missing credit_id"))?;
        let amount_v = cr
            .get("amount_dollars")
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "credit missing amount_dollars"))?;
        let amount = parse_q_value(ORIGIN, channel, "credit.amount_dollars", amount_v)?;
        let effective_at = cr
            .get("created_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("kalshi", t));
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("credit:{id}"),
            amount,
            kind: "credit".to_owned(),
            effective_at,
        });
    }
    Ok(events)
}

fn resolve_kalshi_side(
    channel: &str,
    obj: &Value,
) -> Result<(Side, &'static str), DecodeError> {
    if let Some(outcome) = obj.get("outcome_side").and_then(Value::as_str) {
        return match outcome {
            "yes" => Ok((Side::Buy, "yes_price_dollars")),
            "no" => Ok((Side::Sell, "no_price_dollars")),
            other => Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("unexpected outcome_side {other:?}"),
            )),
        };
    }
    // Derive outcome exposure from (action, side) when `outcome_side` is absent:
    // buy YES / sell NO -> YES exposure (`yes_price_dollars`);
    // buy NO / sell YES -> NO exposure (`no_price_dollars`).
    let action = obj.get("action").and_then(Value::as_str);
    let side = obj.get("side").and_then(Value::as_str);
    match (action, side) {
        (Some("buy") | None, Some("yes")) | (Some("sell"), Some("no")) => {
            Ok((Side::Buy, "yes_price_dollars"))
        }
        (Some("buy") | None, Some("no")) | (Some("sell"), Some("yes")) => {
            Ok((Side::Sell, "no_price_dollars"))
        }
        _ => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("cannot resolve Kalshi side from action={action:?} side={side:?}"),
        )),
    }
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
        let (side, px_field) = resolve_kalshi_side(channel, f)?;
        let qty = if let Some(fp) = f.get("count_fp") {
            parse_q_value(ORIGIN, channel, "count_fp", fp)?
        } else if let Some(c) = f.get("count") {
            parse_q_value(ORIGIN, channel, "count", c)?
        } else {
            return Err(DecodeError::new(ORIGIN, channel, "fill missing count"));
        };
        let px_val = f
            .get(px_field)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("fill missing {px_field}")))?;
        let price = parse_q_value(ORIGIN, channel, px_field, px_val)?;
        let fee = match f.get("fee_cost") {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "fee_cost", v)?,
            _ => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "fill missing fee_cost",
                ))
            }
        };
        // Prefer microsecond-precision `created_time` RFC 3339 over whole-second `ts`.
        let effective_at = f
            .get("created_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("kalshi", t))
            .or_else(|| {
                f.get("ts")
                    .and_then(Value::as_i64)
                    .map(|ts| unix_secs_instant("kalshi", ts))
            });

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
            asset: usd_asset(),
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
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "revenue_dollars", v)?,
            _ => match s.get("revenue").and_then(Value::as_i64) {
                Some(c) => cents_to_q(c),
                None => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "settlement missing revenue",
                    ))
                }
            },
        };
        let yes_cnt = match s.get("yes_count_fp").or_else(|| s.get("yes_count")) {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "yes_count", v)?,
            _ => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "settlement missing yes_count_fp/yes_count",
                ))
            }
        };
        let no_cnt = match s.get("no_count_fp").or_else(|| s.get("no_count")) {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "no_count", v)?,
            _ => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "settlement missing no_count_fp/no_count",
                ))
            }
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
            amount: yes_cnt.min(&no_cnt),
            kind: "pair_redemption".to_owned(),
            effective_at,
        });

        if let Some(val_dollars) = s.get("value_dollars").or_else(|| s.get("value")) {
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
    // Live Kalshi V2 `CreateOrderV2Response`: `{order_id, client_order_id?, fill_count, remaining_count, average_fill_price?, ts_ms}`
    if val.get("order_id").and_then(Value::as_str).is_some()
        && val.get("fill_count").is_some()
        && val.get("remaining_count").is_some()
    {
        let order_id = val
            .get("order_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "v2 create ack missing order_id"))?;
        let client_order_id = match val.get("client_order_id").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let fill_count = parse_q_value(
            ORIGIN,
            channel,
            "fill_count",
            val.get("fill_count").expect("checked is_some"),
        )?;
        let remaining_count = parse_q_value(
            ORIGIN,
            channel,
            "remaining_count",
            val.get("remaining_count").expect("checked is_some"),
        )?;
        let limit = match val.get("average_fill_price").filter(|v| !v.is_null()) {
            Some(v) => parse_q_value(ORIGIN, channel, "average_fill_price", v)?,
            None => Q::zero(),
        };
        let qty = fill_count.add(&remaining_count);
        let terminal = remaining_count.is_zero();
        let status = if terminal {
            if fill_count.is_positive() {
                "executed".to_owned()
            } else {
                "canceled".to_owned()
            }
        } else {
            "resting".to_owned()
        };
        let mut ticker = "";
        if let Some(t) = val.get("ticker").and_then(Value::as_str) {
            ticker = t;
        }
        return Ok(vec![Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(ticker),
            order_id: order_id.to_owned(),
            client_order_id,
            side: Side::Buy,
            limit,
            qty,
            filled: Some(fill_count),
            terminal,
            status,
        }]);
    }

    // Live Kalshi V2 `CancelOrderV2Response`: `{order_id, reduced_by, client_order_id?, ts_ms}`
    if val.get("order_id").and_then(Value::as_str).is_some() && val.get("reduced_by").is_some() {
        let order_id = val
            .get("order_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "v2 cancel ack missing order_id"))?;
        let client_order_id = match val.get("client_order_id").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let reduced_by = parse_q_value(
            ORIGIN,
            channel,
            "reduced_by",
            val.get("reduced_by").expect("checked is_some"),
        )?;
        return Ok(vec![Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(""),
            order_id: order_id.to_owned(),
            client_order_id,
            side: Side::Buy,
            limit: Q::zero(),
            qty: reduced_by,
            filled: None,
            terminal: true,
            status: "canceled".to_owned(),
        }]);
    }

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
        let (side, limit_field) = resolve_kalshi_side(channel, o)?;
        let limit = match o.get(limit_field) {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, limit_field, v)?,
            _ => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("order missing {limit_field}"),
                ))
            }
        };
        let qty = match o
            .get("initial_count_fp")
            .or_else(|| o.get("initial_count"))
        {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "initial_count", v)?,
            _ => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "order missing initial_count_fp/initial_count",
                ))
            }
        };
        let filled = match o.get("fill_count_fp").or_else(|| o.get("fill_count")) {
            Some(v) if !v.is_null() => Some(parse_q_value(ORIGIN, channel, "fill_count", v)?),
            _ => None,
        };
        let status = o
            .get("status")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing status"))?
            .to_owned();
        let terminal = matches!(status.as_str(), "canceled" | "executed");
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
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

fn push_event_terms(channel: &str, events: &mut Vec<Event>, ev: &Value) -> Result<(), DecodeError> {
    let Some(ev_ticker) = ev.get("event_ticker").and_then(Value::as_str) else {
        return Ok(());
    };
    let mut params = Vec::new();
    if let Some(series_ticker) = ev.get("series_ticker").and_then(Value::as_str) {
        if !series_ticker.is_empty() {
            params.push(term_param(
                b"series",
                ParamValue::Agreement {
                    agreement: Agreement::of(Scoped::of(b"kalshi series", series_ticker.as_bytes())),
                },
            ));
        }
    }
    if let Some(me) = ev.get("mutually_exclusive").and_then(Value::as_bool) {
        params.push(term_param(
            b"mutually_exclusive",
            ParamValue::Flag { value: me },
        ));
    }
    if let Some(crt) = ev.get("collateral_return_type").and_then(Value::as_str) {
        if !crt.is_empty() {
            params.push(term_param(
                b"collateral_return_type",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi collateral_return", crt.as_bytes())),
                },
            ));
        }
    }
    if let Some(ft) = ev.get("fee_type_override").and_then(Value::as_str) {
        if !ft.is_empty() {
            params.push(term_param(
                b"fee_type",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                },
            ));
        }
    }
    if let Some(fm) = ev.get("fee_multiplier_override").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "fee_multiplier_override", fm)?;
        params.push(term_param(b"fee_multiplier", ParamValue::Scalar { value: q }));
    }
    events.push(Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi event", ev_ticker.as_bytes())),
        params,
    });
    Ok(())
}

fn push_market(
    channel: &str,
    events: &mut Vec<Event>,
    m: &Value,
    event_ticker_opt: Option<&str>,
    mutually_exclusive: Option<bool>,
) -> Result<(), DecodeError> {
    let ticker = m
        .get("ticker")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "market missing ticker"))?;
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
    if let Some(ex_idx) = m.get("exchange_index").and_then(Value::as_u64) {
        params.push(term_param(
            b"exchange_index",
            ParamValue::Scalar {
                value: Q::from_u64(ex_idx),
            },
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
        if !floor.is_null() {
            let q = parse_q_value(ORIGIN, channel, "floor_strike", floor)?;
            params.push(term_param(b"floor strike", ParamValue::Scalar { value: q }));
        }
    }
    if let Some(cap) = m.get("cap_strike") {
        if !cap.is_null() {
            let q = parse_q_value(ORIGIN, channel, "cap_strike", cap)?;
            params.push(term_param(b"cap strike", ParamValue::Scalar { value: q }));
        }
    }
    if let Some(notional) = m.get("notional_value_dollars") {
        if !notional.is_null() {
            let q = parse_q_value(ORIGIN, channel, "notional_value_dollars", notional)?;
            params.push(term_param(
                b"notional value",
                ParamValue::Scalar { value: q.clone() },
            ));
            params.push(term_param(b"full_payout", ParamValue::Scalar { value: q }));
        }
    }
    if let Some(ranges) = m.get("price_ranges").and_then(Value::as_array) {
        let mut min_step: Option<Q> = None;
        for r in ranges {
            if let Some(step_val) = r.get("step").filter(|v| !v.is_null()) {
                let s = parse_q_value(ORIGIN, channel, "price_ranges.step", step_val)?;
                if s.is_positive() {
                    min_step = Some(match min_step {
                        Some(cur) => cur.min(&s),
                        None => s,
                    });
                }
            }
        }
        if let Some(tick) = min_step {
            params.push(term_param(b"price_tick", ParamValue::Scalar { value: tick }));
        }
    }
    match m.get("fractional_trading_enabled").and_then(Value::as_bool) {
        Some(true) => {
            params.push(term_param(
                b"least_fill",
                ParamValue::Scalar {
                    value: cents_to_q(1),
                },
            ));
        }
        Some(false) => {
            params.push(term_param(
                b"least_fill",
                ParamValue::Scalar { value: Q::one() },
            ));
        }
        None => {
            // Do not guess lot size from `_fp` field names; when a market omits
            // `fractional_trading_enabled`, `View` resolves `least_fill` strictly from the
            // venue's documented `rows/sources/kalshi.json` term (failing closed if absent).
        }
    }
    if let Some(close_time) = m.get("close_time").and_then(Value::as_str) {
        if let Some(inst) = parse_rfc3339("kalshi", close_time) {
            params.push(term_param(b"close time", ParamValue::Instant { value: inst }));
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
    // Emit determination if the market object itself states an official settled/determined value.
    let status = m.get("status").and_then(Value::as_str);
    if matches!(status, Some("determined" | "finalized" | "settled")) {
        if let Some(sv) = m
            .get("settlement_value_dollars")
            .or_else(|| m.get("settlement_value"))
        {
            if !sv.is_null() {
                let payout = parse_q_value(ORIGIN, channel, "settlement_value", sv)?;
                let label = match m.get("result").and_then(Value::as_str) {
                    Some(r) => r.to_owned(),
                    None => String::new(),
                };
                events.push(Event::Determination {
                    listing: listing(ticker),
                    value: payout,
                    unit: usd_per_contract(),
                    basis: None,
                    label,
                    preliminary: status == Some("determined"),
                });
            }
        }
    }
    Ok(())
}

fn decode_markets_or_events(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let mut recognized = false;
    if let Some(markets) = val.get("markets").and_then(Value::as_array) {
        recognized = true;
        for m in markets {
            push_market(channel, &mut events, m, None, None)?;
        }
    }
    if let Some(ev_list) = val.get("events").and_then(Value::as_array) {
        recognized = true;
        for ev in ev_list {
            push_event_terms(channel, &mut events, ev)?;
            let ev_ticker = ev.get("event_ticker").and_then(Value::as_str);
            let me = ev.get("mutually_exclusive").and_then(Value::as_bool);
            if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
                for m in markets {
                    push_market(channel, &mut events, m, ev_ticker, me)?;
                }
            }
        }
    }
    if let Some(ev) = val.get("event") {
        recognized = true;
        push_event_terms(channel, &mut events, ev)?;
        let ev_ticker = ev.get("event_ticker").and_then(Value::as_str);
        let me = ev.get("mutually_exclusive").and_then(Value::as_bool);
        if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
            for m in markets {
                push_market(channel, &mut events, m, ev_ticker, me)?;
            }
        }
    }
    if let Some(single) = val.get("market") {
        recognized = true;
        push_market(channel, &mut events, single, None, None)?;
    }
    if !recognized {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing markets/events/event/market key",
        ));
    }
    Ok(events)
}

fn push_series(channel: &str, events: &mut Vec<Event>, s: &Value) -> Result<(), DecodeError> {
    let ticker = s
        .get("ticker")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "series missing ticker"))?;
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
    if let Some(ft) = s.get("fee_type").and_then(Value::as_str) {
        if !ft.is_empty() {
            params.push(term_param(
                b"fee_type",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                },
            ));
        }
    }
    if let Some(fm) = s.get("fee_multiplier").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "fee_multiplier", fm)?;
        params.push(term_param(b"fee_multiplier", ParamValue::Scalar { value: q }));
    }
    events.push(Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi series", ticker.as_bytes())),
        params,
    });
    Ok(())
}

fn decode_series(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    match val.get("series") {
        Some(Value::Array(list)) => {
            for s in list {
                push_series(channel, &mut events, s)?;
            }
            Ok(events)
        }
        Some(single @ Value::Object(_)) => {
            push_series(channel, &mut events, single)?;
            Ok(events)
        }
        _ => Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing series array or object",
        )),
    }
}

fn decode_rest_orderbook(
    channel: &str,
    stream_id: u64,
    ticker: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let ob = val
        .get("orderbook_fp")
        .or_else(|| val.get("orderbook"))
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing orderbook_fp/orderbook"))?;
    let bids = parse_kalshi_levels(
        channel,
        ob.get("yes_dollars").and_then(Value::as_array),
        false,
    )?;
    let asks = parse_kalshi_levels(
        channel,
        ob.get("no_dollars").and_then(Value::as_array),
        true,
    )?;
    Ok(vec![Event::BookSnapshot {
        origin: ORIGIN.to_owned(),
        stream_id,
        listing: listing(ticker),
        extent: BookExtent::Full,
        bids,
        asks,
        sequence: None,
    }])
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
        let tuple = pair
            .as_array()
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "orderbook level is not an array"))?;
        if tuple.len() < 2 {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "orderbook level tuple shorter than 2",
            ));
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

fn decode_ws(channel: &str, stream_id: u64, val: &Value) -> Result<Vec<Event>, DecodeError> {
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
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "snapshot missing market_ticker")
                })?;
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
                stream_id,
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
            Ok(vec![Event::BookUpdates {
                origin: ORIGIN.to_owned(),
                stream_id,
                listing: listing(ticker),
                updates: vec![LevelUpdate {
                    side,
                    price,
                    qty: delta_qty,
                    op: LevelOp::AddDelta,
                }],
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
                if !yb.is_null() {
                    let px = parse_q_value(ORIGIN, channel, "yes_bid_dollars", yb)?;
                    if let Some(sz) = m.get("yes_bid_size_fp").or_else(|| m.get("yes_bid_size")) {
                        if !sz.is_null() {
                            let qty = parse_q_value(ORIGIN, channel, "yes_bid_size_fp", sz)?;
                            if qty.is_positive() {
                                bids.push(BookLevel { price: px, qty });
                            }
                        }
                    }
                }
            }
            if let Some(ya) = m.get("yes_ask_dollars") {
                if !ya.is_null() {
                    let px = parse_q_value(ORIGIN, channel, "yes_ask_dollars", ya)?;
                    if let Some(sz) = m.get("yes_ask_size_fp").or_else(|| m.get("yes_ask_size")) {
                        if !sz.is_null() {
                            let qty = parse_q_value(ORIGIN, channel, "yes_ask_size_fp", sz)?;
                            if qty.is_positive() {
                                asks.push(BookLevel { price: px, qty });
                            }
                        }
                    }
                }
            }
            Ok(vec![Event::BookSnapshot {
                origin: ORIGIN.to_owned(),
                stream_id,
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
            let px_val = m.get("yes_price_dollars").ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "trade missing yes_price_dollars")
            })?;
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
                None => None,
                Some(other) => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected taker_side {other:?}"),
                    ))
                }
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
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "lifecycle missing ticker"))?;
            let event_type = m
                .get("event_type")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "lifecycle missing event_type"))?;
            match event_type {
                "determined" => {
                    let sv = m
                        .get("settlement_value")
                        .or_else(|| m.get("settlement_value_dollars"))
                        .ok_or_else(|| {
                            DecodeError::new(
                                ORIGIN,
                                channel,
                                "determined lifecycle missing settlement_value",
                            )
                        })?;
                    let payout = parse_q_value(ORIGIN, channel, "settlement_value", sv)?;
                    let label = match m.get("result").and_then(Value::as_str) {
                        Some(r) => r.to_owned(),
                        None => String::new(),
                    };
                    Ok(vec![Event::Determination {
                        listing: listing(ticker),
                        value: payout,
                        unit: usd_per_contract(),
                        basis: None,
                        label,
                        preliminary: true,
                    }])
                }
                "settled" => {
                    if let Some(sv) = m
                        .get("settlement_value")
                        .or_else(|| m.get("settlement_value_dollars"))
                    {
                        if !sv.is_null() {
                            let payout = parse_q_value(ORIGIN, channel, "settlement_value", sv)?;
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
                                preliminary: false,
                            }]);
                        }
                    }
                    Ok(vec![Event::SettlementFinalized {
                        listing: listing(ticker),
                    }])
                }
                "created" => {
                    let mut params = Vec::new();
                    if let Some(meta) = m.get("additional_metadata") {
                        if let Some(ev) = meta.get("event_ticker").and_then(Value::as_str) {
                            params.push(term_param(
                                b"event",
                                ParamValue::Agreement {
                                    agreement: Agreement::of(Scoped::of(
                                        b"kalshi event",
                                        ev.as_bytes(),
                                    )),
                                },
                            ));
                        }
                        if let Some(rp) = meta.get("rules_primary").and_then(Value::as_str) {
                            if !rp.is_empty() {
                                params.push(term_param(
                                    b"primary rules",
                                    ParamValue::Inline {
                                        source: Source::of(Scoped::of(
                                            b"kalshi rules_primary",
                                            ticker.as_bytes(),
                                        )),
                                        text: Text::from_bytes(rp.as_bytes()),
                                    },
                                ));
                            }
                        }
                        if let Some(rs) = meta.get("rules_secondary").and_then(Value::as_str) {
                            if !rs.is_empty() {
                                params.push(term_param(
                                    b"secondary rules",
                                    ParamValue::Inline {
                                        source: Source::of(Scoped::of(
                                            b"kalshi rules_secondary",
                                            ticker.as_bytes(),
                                        )),
                                        text: Text::from_bytes(rs.as_bytes()),
                                    },
                                ));
                            }
                        }
                    }
                    if let Some(close_ts) = m.get("close_ts").and_then(Value::as_i64) {
                        params.push(term_param(
                            b"close time",
                            ParamValue::Instant {
                                value: unix_secs_instant("kalshi", close_ts),
                            },
                        ));
                    }
                    Ok(vec![Event::ListingDeclared {
                        listing: listing(ticker),
                        constituting_source: source("kalshi_rulebook"),
                        params,
                        legs: Vec::new(),
                    }])
                }
                "close_date_updated" => {
                    let close_ts = m
                        .get("close_ts")
                        .and_then(Value::as_i64)
                        .ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "close_date_updated missing close_ts")
                        })?;
                    Ok(vec![Event::ListingDeclared {
                        listing: listing(ticker),
                        constituting_source: source("kalshi_rulebook"),
                        params: vec![term_param(
                            b"close time",
                            ParamValue::Instant {
                                value: unix_secs_instant("kalshi", close_ts),
                            },
                        )],
                        legs: Vec::new(),
                    }])
                }
                "metadata_updated" => {
                    let mut params = Vec::new();
                    if let Some(st) = m.get("strike_type").and_then(Value::as_str) {
                        params.push(term_param(
                            b"strike type",
                            ParamValue::Quantity {
                                quantity: Quantity::of(Scoped::of(
                                    b"kalshi strike_type",
                                    st.as_bytes(),
                                )),
                            },
                        ));
                    }
                    if let Some(floor) = m.get("floor_strike") {
                        if !floor.is_null() {
                            let q = parse_q_value(ORIGIN, channel, "floor_strike", floor)?;
                            params.push(term_param(b"floor strike", ParamValue::Scalar { value: q }));
                        }
                    }
                    if let Some(cap) = m.get("cap_strike") {
                        if !cap.is_null() {
                            let q = parse_q_value(ORIGIN, channel, "cap_strike", cap)?;
                            params.push(term_param(b"cap strike", ParamValue::Scalar { value: q }));
                        }
                    }
                    if let Some(sub) = m.get("yes_sub_title").and_then(Value::as_str) {
                        if !sub.is_empty() {
                            params.push(term_param(
                                b"yes_sub_title",
                                ParamValue::Inline {
                                    source: Source::of(Scoped::of(
                                        b"kalshi yes_sub_title",
                                        ticker.as_bytes(),
                                    )),
                                    text: Text::from_bytes(sub.as_bytes()),
                                },
                            ));
                        }
                    }
                    Ok(vec![Event::ListingDeclared {
                        listing: listing(ticker),
                        constituting_source: source("kalshi_rulebook"),
                        params,
                        legs: Vec::new(),
                    }])
                }
                "price_level_structure_updated" => {
                    let structure = m
                        .get("price_level_structure")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(
                                ORIGIN,
                                channel,
                                "price_level_structure_updated missing price_level_structure",
                            )
                        })?;
                    Ok(vec![Event::ListingDeclared {
                        listing: listing(ticker),
                        constituting_source: source("kalshi_rulebook"),
                        params: vec![term_param(
                            b"price level structure",
                            ParamValue::Quantity {
                                quantity: Quantity::of(Scoped::of(
                                    b"kalshi price_level_structure",
                                    structure.as_bytes(),
                                )),
                            },
                        )],
                        legs: Vec::new(),
                    }])
                }
                "activated" | "deactivated" => {
                    let kind = if event_type == "activated" {
                        LifecycleKind::Activated
                    } else {
                        LifecycleKind::Halted
                    };
                    let effective_at = val
                        .get("sending_ts_ms")
                        .and_then(Value::as_i64)
                        .map(|ms| unix_millis_instant("kalshi", ms));
                    Ok(vec![Event::LifecycleSignal {
                        origin: ORIGIN.to_owned(),
                        target: listing(ticker),
                        kind,
                        detail: event_type.to_owned(),
                        effective_at,
                    }])
                }
                other => Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unhandled market_lifecycle_v2 event_type {other:?}"),
                )),
            }
        }
        "event_lifecycle" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let mut events = Vec::new();
            push_event_terms(channel, &mut events, m)?;
            if events.is_empty() {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "event_lifecycle missing event_ticker",
                ));
            }
            Ok(events)
        }
        "event_fee_update" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ev_ticker = m
                .get("event_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "event_fee_update missing event_ticker")
                })?;
            let mut params = Vec::new();
            if let Some(ft) = m.get("fee_type_override").and_then(Value::as_str) {
                params.push(term_param(
                    b"fee type override",
                    ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                    },
                ));
            }
            if let Some(fm) = m.get("fee_multiplier_override") {
                if !fm.is_null() {
                    let q = parse_q_value(ORIGIN, channel, "fee_multiplier_override", fm)?;
                    params.push(term_param(
                        b"fee multiplier override",
                        ParamValue::Scalar { value: q },
                    ));
                }
            }
            Ok(vec![Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi event", ev_ticker.as_bytes())),
                params,
            }])
        }
        "event_finalized" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ev_ticker = m
                .get("event_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "event_finalized missing event_ticker")
                })?;
            let fin_ts = m
                .get("finalized_ts")
                .and_then(Value::as_i64)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "event_finalized missing finalized_ts")
                })?;
            Ok(vec![Event::LifecycleSignal {
                origin: ORIGIN.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi event", ev_ticker.as_bytes())),
                kind: LifecycleKind::Finalized,
                detail: "event_finalized".to_owned(),
                effective_at: Some(unix_secs_instant("kalshi", fin_ts)),
            }])
        }
        "milestone_updated" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let milestone_id = m
                .get("milestone_id")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "milestone_updated missing milestone_id")
                })?;
            let updated_us = m
                .get("last_updated_ts_us")
                .and_then(Value::as_u64)
                .ok_or_else(|| {
                    DecodeError::new(
                        ORIGIN,
                        channel,
                        "milestone_updated missing last_updated_ts_us",
                    )
                })?;
            let ms_obj = m.get("milestone");
            let category = match ms_obj
                .and_then(|ms| ms.get("category"))
                .and_then(Value::as_str)
            {
                Some(c) => c.to_owned(),
                None => String::new(),
            };
            let updated_i64 = i64::try_from(updated_us).map_err(|_| {
                DecodeError::new(
                    ORIGIN,
                    channel,
                    "milestone_updated last_updated_ts_us exceeds i64 range",
                )
            })?;
            let valid_at = Some(unix_micros_instant("kalshi", updated_i64));

            // Extract genuine measured score/value fields (NEVER store the timestamp as a score!).
            let mut events: Vec<Event> = Vec::new();
            let details_obj = ms_obj
                .and_then(|ms| ms.get("details"))
                .or_else(|| m.get("details"))
                .and_then(Value::as_object);
            if let Some(details) = details_obj {
                for (field, raw_val) in details {
                    if raw_val.is_number() {
                        if let Ok(q) = parse_q_value(ORIGIN, channel, field, raw_val) {
                            events.push(Event::StreamTick {
                                party: Party::of(Scoped::of(b"party", b"kalshi")),
                                quantity: Quantity::of(Scoped::of(
                                    b"kalshi milestone",
                                    format!("{milestone_id}:{field}").as_bytes(),
                                )),
                                stream_label: category.clone(),
                                value: q,
                                unit: pure_unit(),
                                valid_at: valid_at.clone(),
                            });
                        }
                    }
                }
            }
            for field in ["value", "score", "primary_event_score"] {
                if let Some(raw_val) = m
                    .get(field)
                    .or_else(|| ms_obj.and_then(|ms| ms.get(field)))
                {
                    if raw_val.is_number() || raw_val.is_string() {
                        if let Ok(q) = parse_q_value(ORIGIN, channel, field, raw_val) {
                            events.push(Event::StreamTick {
                                party: Party::of(Scoped::of(b"party", b"kalshi")),
                                quantity: Quantity::of(Scoped::of(
                                    b"kalshi milestone",
                                    format!("{milestone_id}:{field}").as_bytes(),
                                )),
                                stream_label: category.clone(),
                                value: q,
                                unit: pure_unit(),
                                valid_at: valid_at.clone(),
                            });
                        }
                    }
                }
            }
            if events.is_empty() {
                // Pure milestone lifecycle/status update without a scalar measurement: emit an
                // orthogonal LifecycleSignal carrying the category/status detail cleanly.
                let detail = match ms_obj
                    .and_then(|ms| ms.get("type").or_else(|| ms.get("status")))
                    .and_then(Value::as_str)
                {
                    Some(st) if !category.is_empty() => format!("{category}:{st}"),
                    Some(st) => st.to_owned(),
                    None => category,
                };
                events.push(Event::LifecycleSignal {
                    origin: ORIGIN.to_owned(),
                    target: Agreement::of(Scoped::of(b"kalshi milestone", milestone_id.as_bytes())),
                    kind: LifecycleKind::Activated,
                    detail,
                    effective_at: valid_at,
                });
            }
            Ok(events)
        }
        "cfbenchmarks_value" | "cfbenchmarks_value_5hz" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let index = m
                .get("index_id")
                .and_then(Value::as_str)
                .or_else(|| m.get("symbol").and_then(Value::as_str))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing index_id"))?;
            let val_field = m
                .get("value_usd")
                .or_else(|| m.get("value"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing value_usd"))?;
            let value = parse_q_value(ORIGIN, channel, "cfb.value_usd", val_field)?;
            let valid_at = m
                .get("source_ts_ms")
                .and_then(Value::as_i64)
                .map(|ms| unix_millis_instant("cfbenchmarks", ms))
                .or_else(|| {
                    m.get("ts")
                        .and_then(Value::as_i64)
                        .map(|s| unix_secs_instant("cfbenchmarks", s))
                });
            Ok(vec![Event::StreamTick {
                party: Party::of(Scoped::of(b"party", b"cfbenchmarks")),
                quantity: Quantity::of(Scoped::of(b"cfbenchmarks", index.as_bytes())),
                stream_label: index.to_owned(),
                value,
                unit: usd_unit(),
                valid_at,
            }])
        }
        "subscribed" | "unsubscribed" | "ok" | "list_subscriptions" => Ok(Vec::new()),
        "error" => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("Kalshi WS error frame: {val}"),
        )),
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled Kalshi WS type {other:?}"),
        )),
    }
}
