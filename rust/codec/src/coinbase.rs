//! Typed Coinbase Advanced Trade REST v3, v2 Transactions, and WebSocket decoders.
//!
//! Exact tie-out realized from `rows/evidence/fixtures/coinbase/account/usd_order_settlement.json`:
//! - USD v2 account transactions (`status == "completed"`) post `amount.amount`.
//! - Advanced Trade `fills` with `size_in_quote == true` post `-commission` once per fill in the
//!   product's quote asset (`keeperQuoteFeeOnce`). Their native quote denomination survives;
//!   a rounded reported price is not used to invent a base quantity.
//! - `accounts` attest `total_cash = available + hold`, `available`, and `hold` across all assets.
//! - `ws/advanced` `l2_data` emits atomic `Event::BookUpdates` batches with `LevelOp::SetLevel`
//!   (`0` removes level); `ticker` updates orthogonal `BookExtent::Top` quotes without touching L2.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use serde_json::Value;
use view::{AccountFact, Event, LevelOp, LevelUpdate, LifecycleKind, PostingInputs, QuotedCashTerms, QuotedTrade, WalletTradePosting};

use crate::num::{asset, parse_q_value, parse_rfc3339, usd_asset};
use crate::DecodeError;

const ORIGIN: &str = "coinbase";

fn listing(product_id: &str) -> Agreement {
    Agreement::of(Scoped::of(b"coinbase product", product_id.as_bytes()))
}

fn source() -> Source {
    Source::of(Scoped::of(b"coinbase source", b"coinbase_advanced_api"))
}

fn quote_currency_of(channel: &str, product_id: &str) -> Result<String, DecodeError> {
    let (_, suffix) = product_id.rsplit_once('-').ok_or_else(|| {
        DecodeError::new(
            ORIGIN,
            channel,
            format!("product_id {product_id:?} lacks quote currency suffix"),
        )
    })?;
    if suffix.is_empty() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("empty quote currency in {product_id:?}"),
        ));
    }
    // US CFTC Coinbase Derivatives contracts carry `-CDE` suffix and settle in USD.
    if suffix == "CDE" {
        return Ok("USD".to_owned());
    }
    Ok(suffix.to_owned())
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
        "issuer/gmail" => crate::issuer::coinbase_receipt(account, &val, payload),
        "rest/accounts" => decode_accounts(channel, account, &val),
        "rest/products" | "rest/product" => decode_products(channel, &val),
        "rest/fills" => decode_fills(channel, account, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "rest/transactions" => decode_transactions(channel, account, &val),
        "rest/transaction_summary" => decode_transaction_summary(channel, account, &val, payload),
        "rest/fcm_balance" | "rest/balance_summary" => decode_fcm_balance(channel, account, &val),
        "rest/cfm_positions" => decode_cfm_positions(channel, account, &val),
        "rest/cfm_margin_window" => decode_cfm_margin_window(channel, account, &val),
        "ws/market" | "ws/advanced" => decode_ws_market(channel, stream_id, &val),
        "ws/user" => decode_ws_user(channel, account, &val),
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
        let cur = acc
            .get("currency")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "account missing currency"))?;
        let avail = parse_q_value(
            ORIGIN,
            channel,
            "available_balance.value",
            acc.get("available_balance")
                .and_then(|v| v.get("value"))
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "account missing available_balance.value")
                })?,
        )?;
        let hold = match acc.get("hold").and_then(|v| v.get("value")) {
            Some(v) if !v.is_null() => Some(parse_q_value(ORIGIN, channel, "hold.value", v)?),
            _ => None,
        };
        let total_cash = hold.as_ref().map(|h| avail.add(h));
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            total_cash,
            available: Some(avail),
            hold,
            net_liquidation: None,
        });
    }
    Ok(events)
}

fn decode_fcm_balance(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(summary) = val.get("balance_summary") else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing balance_summary key",
        ));
    };
    if summary.is_null() {
        return Ok(Vec::new());
    }
    let total_cash = match summary
        .get("total_usd_balance")
        .and_then(|v| v.get("value"))
    {
        Some(v) if !v.is_null() => Some(parse_q_value(ORIGIN, channel, "total_usd_balance", v)?),
        _ => None,
    };
    let available = match summary
        .get("futures_buying_power")
        .and_then(|v| v.get("value"))
    {
        Some(v) if !v.is_null() => Some(parse_q_value(ORIGIN, channel, "futures_buying_power", v)?),
        _ => None,
    };
    if total_cash.is_none() && available.is_none() {
        return Ok(Vec::new());
    }
    Ok(vec![Event::BalanceAttested {
        origin: ORIGIN.to_owned(),
        account: format!("{account}:fcm"),
        asset: usd_asset(),
        total_cash,
        available,
        hold: None,
        net_liquidation: None,
    }])
}

fn push_product(channel: &str, events: &mut Vec<Event>, p: &Value) -> Result<(), DecodeError> {
    let pid = p
        .get("product_id")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "product missing product_id"))?;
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
            value: ParamValue::Asset {
                asset: asset(quote),
            },
        });
    }
    for (json_key, param_code) in [
        ("price_increment", b"price_tick".as_slice()),
        ("base_increment", b"least_fill".as_slice()),
        ("quote_increment", b"quote_increment".as_slice()),
    ] {
        if let Some(v) = p.get(json_key).filter(|v| !v.is_null()) {
            let empty_str = matches!(v, Value::String(s) if s.is_empty());
            if !empty_str {
                let q = parse_q_value(ORIGIN, channel, json_key, v)?;
                if q.is_positive() {
                    params.push(Param {
                        quantity: Quantity::of(Scoped::of(b"term", param_code)),
                        value: ParamValue::Scalar { value: q },
                    });
                }
            }
        }
    }
    if let Some(cs) = p
        .get("future_product_details")
        .and_then(|f| f.get("contract_size"))
        .filter(|v| !v.is_null())
    {
        let empty_str = matches!(cs, Value::String(s) if s.is_empty());
        if !empty_str {
            let q = parse_q_value(ORIGIN, channel, "contract_size", cs)?;
            if q.is_positive() {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"contract_size")),
                    value: ParamValue::Scalar { value: q },
                });
            }
        }
    }
    events.push(Event::ListingDeclared {
        listing: listing(pid),
        constituting_source: source(),
        params,
        legs: Vec::new(),
    });
    Ok(())
}

fn decode_products(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    if let Some(arr) = val.get("products").and_then(Value::as_array) {
        for p in arr {
            push_product(channel, &mut events, p)?;
        }
    } else if val.get("product_id").is_some() {
        push_product(channel, &mut events, val)?;
    } else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing products/product_id",
        ));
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
        let quote_code = quote_currency_of(channel, product_id)?;
        let quote_asset = asset(&quote_code);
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
        let raw_size = parse_q_value(
            ORIGIN,
            channel,
            "size",
            f.get("size")
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing size"))?,
        )?;
        let size_in_quote = f
            .get("size_in_quote")
            .and_then(Value::as_bool)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing size_in_quote"))?;
        let fee = match f.get("commission") {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "commission", v)?,
            _ => return Err(DecodeError::new(ORIGIN, channel, "fill missing commission")),
        };
        let effective_at = f
            .get("trade_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("coinbase", t));

        // `keeperQuoteFeeOnce`: Coinbase v2 transactions omit quote-sized fill commissions, so
        // post `-commission` strictly when `size_in_quote == true` in the product's quote asset.
        if size_in_quote {
            let at = effective_at.clone().ok_or_else(||
                DecodeError::new(ORIGIN, channel, "quote execution missing trade_time"))?;
            let occurrence_id = crate::accounting::identity(&["quote-execution", ORIGIN, account, trade_id]);
            let posting_id = format!("cb_fee:{trade_id}");
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(), account: account.to_owned(), asset: quote_asset.clone(),
                fact: AccountFact::QuoteExecution { execution: Box::new(view::QuoteExecution {
                    occurrence_id, record_id: trade_id.to_owned(), order_id: order_id.to_owned(),
                    listing: listing(product_id), side, price: price.clone(), quote_size: raw_size.clone(),
                    effective_at: at,
                }) },
            });
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(), account: account.to_owned(), asset: quote_asset.clone(),
                fact: AccountFact::OrderCashLeg { leg: Box::new(view::OrderCashLeg {
                    occurrence_id, record_id: trade_id.to_owned(), posting_id: posting_id.clone(),
                    order_id: order_id.to_owned(), listing: listing(product_id),
                    kind: view::OrderCashLegKind::Commission,
                }) },
            });
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: quote_asset.clone(),
                posting_id,
                amount: fee.neg(),
                kind: "commission".to_owned(),
                effective_at,
            });
            continue;
        }
        events.push(Event::Fill {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: quote_asset,
            listing: listing(product_id),
            order_id: order_id.to_owned(),
            trade_id: trade_id.to_owned(),
            side,
            price,
            qty: raw_size,
            fee,
        });
    }
    Ok(events)
}

fn decode_orders(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut list: Vec<&Value> = Vec::new();
    if let Some(arr) = val.get("orders").and_then(Value::as_array) {
        for o in arr {
            list.push(o);
        }
    } else if let Some(single) = val.get("order") {
        list.push(single);
    } else {
        return Err(DecodeError::new(ORIGIN, channel, "missing orders/order"));
    }
    let mut events = Vec::new();
    for o in list {
        if let Some(ev) = parse_order_object(channel, account, o)? {
            events.push(ev);
        }
        retain_quote_order(channel, account, o, &mut events)?;
    }
    Ok(events)
}

fn retain_quote_order(channel: &str, account: &str, order: &Value, events: &mut Vec<Event>)
    -> Result<(), DecodeError>
{
    if order.get("side").and_then(Value::as_str) != Some("BUY")
        || order.get("product_type").and_then(Value::as_str) != Some("SPOT")
        || order.get("status").and_then(Value::as_str) != Some("FILLED")
        || order.get("settled").and_then(Value::as_bool) != Some(true)
        || order.get("size_in_quote").and_then(Value::as_bool) != Some(true)
        || order.get("size_inclusive_of_fees").and_then(Value::as_bool) != Some(true)
        || order.get("pending_cancel").and_then(Value::as_bool) != Some(false)
        || order.get("current_pending_replace").is_some_and(|value| !value.is_null()) {
        return Ok(());
    }
    let Some(configuration) = order.get("order_configuration").and_then(Value::as_object)
        .filter(|configuration| configuration.len() == 1)
        .and_then(|configuration| configuration.get("market_market_ioc")) else { return Ok(()); };
    let Some(quote_size) = configuration.get("quote_size") else { return Ok(()); };
    let text = |name: &str| -> Result<&str, DecodeError> {
        order.get(name).and_then(Value::as_str).filter(|text| !text.is_empty())
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("completed quote order missing {name}")))
    };
    let number = |name: &str| -> Result<Q, DecodeError> {
        parse_q_value(ORIGIN, channel, name, order.get(name).ok_or_else(||
            DecodeError::new(ORIGIN, channel, format!("completed quote order missing {name}")))?)
    };
    let order_id = text("order_id")?;
    let product_id = text("product_id")?;
    let Some((base, quote)) = product_id.rsplit_once('-').filter(|(base, quote)| !base.is_empty() && !quote.is_empty())
        else { return Err(DecodeError::new(ORIGIN, channel, "spot order lacks native asset pair")); };
    let effective_at = parse_rfc3339(ORIGIN, text("last_fill_time")?)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "completed quote order invalid last_fill_time"))?;
    let fill_count = text("number_of_fills")?.parse::<usize>().map_err(|error|
        DecodeError::new(ORIGIN, channel, format!("completed quote order fill count: {error}")))?;
    events.push(Event::AccountEvidence {
        origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(quote),
        fact: AccountFact::QuoteOrderCommitment { commitment: Box::new(view::QuoteOrderCommitment {
            occurrence_id: crate::accounting::identity(&["quote-order", ORIGIN, account, order_id]),
            record_id: order_id.to_owned(), order_id: order_id.to_owned(), listing: listing(product_id),
            base_asset: asset(base), quote_asset: asset(quote),
            quote_size: parse_q_value(ORIGIN, channel, "quote_size", quote_size)?,
            filled_base: number("filled_size")?, filled_quote: number("filled_value")?,
            total_fees: number("total_fees")?, total_after_fees: number("total_value_after_fees")?,
            fill_count, completed: true, effective_at,
        }) },
    });
    Ok(())
}

fn parse_order_object(
    channel: &str,
    account: &str,
    o: &Value,
) -> Result<Option<Event>, DecodeError> {
    let order_id = o
        .get("order_id")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing order_id"))?;
    let product_id = o
        .get("product_id")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing product_id"))?;
    let quote_code = quote_currency_of(channel, product_id)?;
    let side = match o
        .get("side")
        .or_else(|| o.get("order_side"))
        .and_then(Value::as_str)
    {
        Some("BUY") => Side::Buy,
        Some("SELL") => Side::Sell,
        other => {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("unexpected Coinbase order side {other:?}"),
            ))
        }
    };
    let status = match o.get("status").and_then(Value::as_str) {
        Some(s) => s.to_owned(),
        None => "UNKNOWN".to_owned(),
    };
    let terminal = matches!(
        status.as_str(),
        "FILLED" | "CANCELLED" | "EXPIRED" | "FAILED"
    );
    let client_order_id = match o.get("client_order_id").and_then(Value::as_str) {
        Some(s) => s.to_owned(),
        None => String::new(),
    };
    let filled = match o
        .get("filled_size")
        .or_else(|| o.get("cumulative_quantity"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        Some(v) => Some(parse_q_value(ORIGIN, channel, "filled_size", v)?),
        None => None,
    };
    let mut limit = Q::zero();
    let mut qty = Q::zero();
    let mut quote_sized = false;
    if let Some(lp) = o
        .get("limit_price")
        .or_else(|| o.get("avg_price"))
        .or_else(|| o.get("average_filled_price"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        limit = parse_q_value(ORIGIN, channel, "limit_price", lp)?;
    }
    if let Some(cfg) = o.get("order_configuration").and_then(Value::as_object) {
        if cfg.len() != 1 {
            return Err(DecodeError::new(ORIGIN, channel, "order has ambiguous native configuration"));
        }
        for inner in cfg.values() {
            if let Some(v) = inner
                .get("limit_price")
                .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
            {
                limit = parse_q_value(ORIGIN, channel, "order_configuration.limit_price", v)?;
            }
            let present = |value: &&Value| !value.is_null() && !matches!(value, Value::String(s) if s.is_empty());
            let base = inner.get("base_size").filter(present);
            let quote = inner.get("quote_size").filter(present);
            let native_size = match (base, quote, o.get("size_in_quote").and_then(Value::as_bool)) {
                (Some(base), _, Some(false)) | (Some(base), None, None) => Some(base),
                (_, Some(quote), Some(true)) | (None, Some(quote), None) => {
                    quote_sized = true;
                    Some(quote)
                }
                (None, None, _) => None,
                (Some(_), Some(_), None) | (None, Some(_), Some(false)) | (Some(_), None, Some(true)) =>
                    return Err(DecodeError::new(ORIGIN, channel, "order size fields disagree with their native denomination")),
            };
            if let Some(v) = native_size {
                qty = parse_q_value(ORIGIN, channel, "order_configuration.size", v)?;
            }
        }
    }
    if qty.is_zero() {
        if let Some(v) = o
            .get("leaves_quantity")
            .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
        {
            let leaves = parse_q_value(ORIGIN, channel, "leaves_quantity", v)?;
            qty = match &filled {
                Some(f) => f.add(&leaves),
                None => leaves,
            };
        } else if let Some(f) = &filled {
            qty = f.clone();
        }
    }
    let base_size = |amount| {
        if o.get("product_type").and_then(Value::as_str) == Some("SPOT") {
            let (base, _) = product_id.rsplit_once('-').expect("native product quote currency checked");
            view::OrderSize::in_asset(amount, asset(base))
        } else {
            view::OrderSize::for_listing(amount, &listing(product_id))
        }
    };
    let size = if quote_sized { view::OrderSize::in_asset(qty, asset(&quote_code)) }
        else { base_size(qty) };
    Ok(Some(Event::OrderState {
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        asset: asset(&quote_code),
        listing: listing(product_id),
        order_id: order_id.to_owned(),
        client_order_id,
        side,
        context: Vec::new(),
        limit,
        size,
        filled: filled.map(base_size),
        terminal,
        status,
    }))
}

fn decode_cfm_positions(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(positions) = val.get("positions").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "cfm/positions missing positions array",
        ));
    };
    let mut events = Vec::new();
    for pos in positions {
        let pid = pos
            .get("product_id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfm position missing product_id"))?;
        let raw_cnt = match pos.get("number_of_contracts").filter(|v| !v.is_null()) {
            Some(v) => parse_q_value(ORIGIN, channel, "number_of_contracts", v)?,
            None => Q::zero(),
        };
        let qty = match pos.get("side").and_then(Value::as_str) {
            Some("SHORT") => raw_cnt.neg(),
            Some("LONG") | None => raw_cnt,
            Some(other) => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected Coinbase cfm position side {other:?}"),
                ))
            }
        };
        let cost_basis = match pos
            .get("avg_entry_price")
            .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
        {
            Some(v) => Some(parse_q_value(ORIGIN, channel, "avg_entry_price", v)?),
            None => None,
        };
        let unrealized_pnl = match pos
            .get("unrealized_pnl")
            .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
        {
            Some(v) => Some(parse_q_value(ORIGIN, channel, "unrealized_pnl", v)?),
            None => None,
        };
        events.push(Event::PositionAttested {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            asset: Some(usd_asset()),
            listing: listing(pid),
            qty,
            cost_basis,
            realized_pnl: None,
            unrealized_pnl,
        });
    }
    Ok(events)
}

fn decode_cfm_margin_window(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let mut params = Vec::new();
    if let Some(mw) = val.get("margin_window").filter(|v| v.is_object()) {
        if let Some(mt) = mw.get("margin_window_type").and_then(Value::as_str) {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", b"margin_window_type")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"coinbase margin_window_type",
                        mt.as_bytes(),
                    )),
                },
            });
        }
        return Ok(vec![Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(
                b"coinbase fcm",
                format!("{account}:fcm").as_bytes(),
            )),
            params,
        }]);
    }
    // Published HTTP 403 error schema (`{"error":"PERMISSION_DENIED","code":7,"message":...}` or
    // `{"error":"..."}`) returned when the account has no intraday futures margin profile.
    if let Some(err_str) = val
        .get("error")
        .or_else(|| val.get("message"))
        .and_then(Value::as_str)
    {
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"fcm_margin_profile_error")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"coinbase error", err_str.as_bytes())),
            },
        });
        return Ok(vec![Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(
                b"coinbase fcm",
                format!("{account}:fcm").as_bytes(),
            )),
            params,
        }]);
    }
    Err(DecodeError::new(
        ORIGIN,
        channel,
        "cfm/margin_window missing margin_window or error object",
    ))
}

fn decode_transaction_summary(
    channel: &str,
    account: &str,
    val: &Value,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let Some(tier) = val.get("fee_tier") else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "transaction_summary missing fee_tier",
        ));
    };
    let mut params = Vec::new();
    for (json_key, param_code) in [
        ("taker_fee_rate", b"taker_fee_rate".as_slice()),
        ("maker_fee_rate", b"maker_fee_rate".as_slice()),
    ] {
        if let Some(v) = tier.get(json_key).filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, json_key, v)?;
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", param_code)),
                value: ParamValue::Scalar { value: q },
            });
        }
    }
    if params.is_empty() {
        return Err(DecodeError::new(ORIGIN, channel, "fee tier contains no native rates"));
    }
    let document = crate::accounting::native_document(ORIGIN, channel, account, payload);
    let observation = view::AgreementTermsObservation { params, source: document.version().clone() };
    Ok(vec![document.into_event(), Event::AgreementTermsObservation {
        agreement: Agreement::of(Scoped::of(b"coinbase account", account.as_bytes())),
        observation: Box::new(observation),
    }])
}

fn transaction_wallet(channel: &str, tx: &Value, id: &str) -> Result<Option<Agreement>, DecodeError> {
    let Some(path) = tx.get("resource_path").and_then(Value::as_str) else { return Ok(None); };
    let fields: Vec<_> = path.split('/').collect();
    if fields.len() != 6 || !fields[0].is_empty() || fields[1] != "v2" || fields[2] != "accounts"
        || fields[3].is_empty() || fields[4] != "transactions" || fields[5] != id {
        return Err(DecodeError::new(ORIGIN, channel, "native transaction resource path disagrees with its identity"));
    }
    Ok(Some(Agreement::of(Scoped::of(b"coinbase wallet", fields[3].as_bytes()))))
}

fn decode_transactions(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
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
        let posting_id = format!("cb_tx:{id}");
        if matches!(kind.as_str(), "staking_transfer" | "unstaking_transfer" | "wrap_asset" | "unwrap_asset") {
            let wallet = transaction_wallet(channel, tx, id)?.ok_or_else(||
                DecodeError::new(ORIGIN, channel, "native custody movement lacks its wallet identity"))?;
            let effective = effective_at.clone().ok_or_else(||
                DecodeError::new(ORIGIN, channel, "native custody movement lacks its effective time"))?;
            let (relation, from, to) = match kind.as_str() {
                "staking_transfer" => (view::CustodyMovementKind::Transfer, "primary account", "staked account"),
                "unstaking_transfer" => (view::CustodyMovementKind::Transfer, "staked account", "primary account"),
                "wrap_asset" => (view::CustodyMovementKind::Conversion, "staked asset", "wrapped asset"),
                "unwrap_asset" => (view::CustodyMovementKind::Conversion, "wrapped asset", "staked asset"),
                _ => unreachable!("explicit custody transaction grammar"),
            };
            events.push(Event::AccountEvidence { origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(cur),
                fact: AccountFact::CustodyMovement { movement: Box::new(view::CustodyMovement {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, account, "custody", id]),
                    record_id: id.to_owned(), posting_id: posting_id.clone(), wallet, kind: relation, native_type: kind.clone(),
                    from: Agreement::of(Scoped::of(b"coinbase custody arrangement", from.as_bytes())),
                    to: Agreement::of(Scoped::of(b"coinbase custody arrangement", to.as_bytes())),
                    assessed_quantity: amt.clone(), effective_at: effective,
                }) },
            });
        }
        if kind == "advanced_trade_fill" {
            if let Some(fill) = tx.get("advanced_trade_fill").filter(|fill|
                fill.get("order_side").and_then(Value::as_str) == Some("buy")) {
                let order_id = fill.get("order_id").and_then(Value::as_str).filter(|id| !id.is_empty());
                let product = fill.get("product_id").and_then(Value::as_str);
                if let (Some(order_id), Some(product)) = (order_id, product) {
                    let pair = product.rsplit_once('-');
                    let leg = match pair {
                        Some((_, quote)) if cur == quote => Some(view::OrderCashLegKind::Principal),
                        Some((base, _)) if cur == base => Some(view::OrderCashLegKind::AcquiredAsset),
                        Some(_) | None => None,
                    };
                    if let Some(kind) = leg {
                        events.push(Event::AccountEvidence {
                            origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(cur),
                            fact: AccountFact::OrderCashLeg { leg: Box::new(view::OrderCashLeg {
                                occurrence_id: crate::accounting::identity(&["order-wallet", ORIGIN, account, id]),
                                record_id: id.to_owned(), posting_id: posting_id.clone(),
                                order_id: order_id.to_owned(), listing: listing(product), kind,
                            }) },
                        });
                    }
                }
            }
        }
        if matches!(kind.as_str(), "buy" | "sell" | "trade") {
            if let (Some(operation), Some(at)) = (tx.get(kind.as_str()).filter(|v| v.is_object()), effective_at.clone()) {
                let wallet = transaction_wallet(channel, tx, id)?;
                retain_retail_trade(channel, account, id, &posting_id, &kind, cur, &amt, at, wallet, operation, &mut events)?;
            }
        }
        if matches!(kind.as_str(), "fiat_deposit" | "fiat_withdrawal" | "send" | "receive") {
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(cur),
                fact: AccountFact::PostingInputs { posting: PostingInputs {
                    occurrence_id: crate::accounting::identity(&["external-transfer", ORIGIN, account, id]),
                    record_id: id.to_owned(), posting_id: posting_id.clone(), kind: "external_transfer".to_owned(),
                    listing: Agreement::of(Scoped::of(b"coinbase transfer", id.as_bytes())),
                    inputs: vec![("transferred_quantity".to_owned(), amt.clone())],
                    effective_at: effective_at.clone(), order_id: None,
                } },
            });
        }
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            posting_id,
            amount: amt,
            kind,
            effective_at,
        });
    }
    Ok(events)
}

#[allow(clippy::too_many_arguments)]
fn retain_retail_trade(channel: &str, account: &str, record_id: &str, posting_id: &str,
    kind: &str, currency: &str, quantity: &Q, at: exact::instant::UtcInstant,
    wallet: Option<Agreement>, operation: &Value, events: &mut Vec<Event>) -> Result<(), DecodeError>
{
    let Some(operation_id) = operation.get("id").and_then(Value::as_str).filter(|id| !id.is_empty())
        else { return Ok(()); };
    if kind == "trade" {
        let occurrence_id = crate::accounting::identity(&["retail-operation", ORIGIN, account, operation_id, record_id]);
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(currency),
            fact: AccountFact::WalletTradePosting { posting: Box::new(WalletTradePosting {
                operation_id: operation_id.to_owned(), wallet, occurrence_id, record_id: record_id.to_owned(),
                posting_id: posting_id.to_owned(), side: None, cash: None,
                assessed_quantity: Some(quantity.clone()), effective_at: at,
            }) },
        });
        return Ok(());
    }
    let Some(quote) = operation.get("subtotal").and_then(|v| v.get("currency")).and_then(Value::as_str)
        else { return Ok(()); };
    let money = |name: &str| -> Result<Option<Q>, DecodeError> {
        let Some(value) = operation.get(name).filter(|value| value.is_object()) else { return Ok(None); };
        if value.get("currency").and_then(Value::as_str) != Some(quote) {
            return Err(DecodeError::new(ORIGIN, channel, "retail operation has inconsistent quote currencies"));
        }
        value.get("amount").map(|value| parse_q_value(ORIGIN, channel, name, value)).transpose()
    };
    let Some(total) = money("total")? else { return Ok(()); };
    let breakdown = match (money("subtotal")?, money("fee")?) {
        (Some(subtotal), Some(fee)) => Some(view::QuotedCashBreakdown { subtotal, fee }),
        // The original completed operation may disclose an inclusive total without a fee
        // component. That total remains a contract; omission is not a stated zero fee.
        (Some(_) | None, None) | (None, Some(_)) => None,
    };
    let side = if kind == "buy" { Side::Buy } else { Side::Sell };
    let cash = QuotedCashTerms { asset: asset(quote), total, breakdown };
    let occurrence_id = crate::accounting::identity(&["retail-operation", ORIGIN, account, operation_id, record_id]);
    if currency != quote {
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(currency),
            fact: AccountFact::QuotedTrade { trade: Box::new(QuotedTrade {
                operation_id: operation_id.to_owned(), occurrence_id, record_id: record_id.to_owned(),
                side, base_asset: asset(currency), quantity: match side {
                    Side::Buy => quantity.clone(), Side::Sell => quantity.neg(),
                }, cash: cash.clone(), effective_at: at.clone(),
            }) },
        });
    }
    events.push(Event::AccountEvidence {
        origin: ORIGIN.to_owned(), account: account.to_owned(), asset: asset(currency),
        fact: AccountFact::WalletTradePosting { posting: Box::new(WalletTradePosting {
            operation_id: operation_id.to_owned(), wallet, occurrence_id, record_id: record_id.to_owned(),
            posting_id: posting_id.to_owned(), side: Some(side), cash: Some(cash),
            assessed_quantity: None, effective_at: at,
        }) },
    });
    Ok(())
}

fn decode_ws_market(channel: &str, stream_id: u64, val: &Value) -> Result<Vec<Event>, DecodeError> {
    if val.get("type").and_then(Value::as_str) == Some("error") {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("Coinbase WS error frame: {val}"),
        ));
    }
    let ws_channel = val
        .get("channel")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "WS message missing channel"))?;
    let seq = val.get("sequence_num").and_then(Value::as_u64);
    let mut events = Vec::new();
    match ws_channel {
        "subscriptions" | "heartbeats" => Ok(events),
        "l2_data" => {
            let ev_list = val
                .get("events")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "l2_data missing events"))?;
            for ev in ev_list {
                let pid = ev
                    .get("product_id")
                    .and_then(Value::as_str)
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "l2_data event missing product_id")
                    })?;
                let updates = ev.get("updates").and_then(Value::as_array).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "l2_data event missing updates")
                })?;
                let ev_type = ev.get("type").and_then(Value::as_str).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "l2_data event missing type")
                })?;
                match ev_type {
                    "snapshot" => {
                        let mut bids = Vec::new();
                        let mut asks = Vec::new();
                        for u in updates {
                            let side_s =
                                u.get("side").and_then(Value::as_str).ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "l2_data update missing side")
                                })?;
                            let price = parse_q_value(
                                ORIGIN,
                                channel,
                                "price_level",
                                u.get("price_level").ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "missing price_level")
                                })?,
                            )?;
                            let qty = parse_q_value(
                                ORIGIN,
                                channel,
                                "new_quantity",
                                u.get("new_quantity").ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "missing new_quantity")
                                })?,
                            )?;
                            match side_s {
                                "bid" => bids.push(BookLevel { price, qty }),
                                "offer" => asks.push(BookLevel { price, qty }),
                                other => {
                                    return Err(DecodeError::new(
                                        ORIGIN,
                                        channel,
                                        format!("unexpected Coinbase l2 side {other:?}"),
                                    ))
                                }
                            }
                        }
                        events.push(Event::BookSnapshot {
                            origin: ORIGIN.to_owned(),
                            stream_id,
                            listing: listing(pid),
                            extent: BookExtent::Full,
                            bids,
                            asks,
                            sequence: seq,
                        });
                    }
                    "update" => {
                        let mut batch = Vec::with_capacity(updates.len());
                        for u in updates {
                            let side_s =
                                u.get("side").and_then(Value::as_str).ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "l2_data update missing side")
                                })?;
                            let price = parse_q_value(
                                ORIGIN,
                                channel,
                                "price_level",
                                u.get("price_level").ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "missing price_level")
                                })?,
                            )?;
                            let qty = parse_q_value(
                                ORIGIN,
                                channel,
                                "new_quantity",
                                u.get("new_quantity").ok_or_else(|| {
                                    DecodeError::new(ORIGIN, channel, "missing new_quantity")
                                })?,
                            )?;
                            let side = match side_s {
                                "bid" => Side::Buy,
                                "offer" => Side::Sell,
                                other => {
                                    return Err(DecodeError::new(
                                        ORIGIN,
                                        channel,
                                        format!("unexpected Coinbase l2 side {other:?}"),
                                    ))
                                }
                            };
                            batch.push(LevelUpdate {
                                side,
                                price,
                                qty,
                                op: LevelOp::SetLevel,
                            });
                        }
                        if !batch.is_empty() {
                            events.push(Event::BookUpdates {
                                origin: ORIGIN.to_owned(),
                                stream_id,
                                listing: listing(pid),
                                updates: batch,
                                sequence: seq,
                            });
                        }
                    }
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unhandled Coinbase l2_data event type {other:?}"),
                        ))
                    }
                }
            }
            Ok(events)
        }
        "ticker" => {
            let ev_list = val
                .get("events")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ticker missing events"))?;
            for ev in ev_list {
                let tickers = ev
                    .get("tickers")
                    .and_then(Value::as_array)
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ticker missing tickers"))?;
                for t in tickers {
                    let pid = t.get("product_id").and_then(Value::as_str).ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "ticker missing product_id")
                    })?;
                    let mut bids = Vec::new();
                    let mut asks = Vec::new();
                    if let (Some(bp), Some(bq)) = (t.get("best_bid"), t.get("best_bid_quantity")) {
                        if !bp.is_null() && !bq.is_null() {
                            let price = parse_q_value(ORIGIN, channel, "best_bid", bp)?;
                            let qty = parse_q_value(ORIGIN, channel, "best_bid_quantity", bq)?;
                            if qty.is_positive() {
                                bids.push(BookLevel { price, qty });
                            }
                        }
                    }
                    if let (Some(ap), Some(aq)) = (t.get("best_ask"), t.get("best_ask_quantity")) {
                        if !ap.is_null() && !aq.is_null() {
                            let price = parse_q_value(ORIGIN, channel, "best_ask", ap)?;
                            let qty = parse_q_value(ORIGIN, channel, "best_ask_quantity", aq)?;
                            if qty.is_positive() {
                                asks.push(BookLevel { price, qty });
                            }
                        }
                    }
                    if !bids.is_empty() || !asks.is_empty() {
                        events.push(Event::BookSnapshot {
                            origin: ORIGIN.to_owned(),
                            stream_id,
                            listing: listing(pid),
                            extent: BookExtent::Top,
                            bids,
                            asks,
                            sequence: seq,
                        });
                    }
                }
            }
            Ok(events)
        }
        "market_trades" => {
            let ev_list = val
                .get("events")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "market_trades missing events"))?;
            for ev in ev_list {
                let trades = ev.get("trades").and_then(Value::as_array).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "market_trades missing trades")
                })?;
                for tr in trades {
                    let pid = tr
                        .get("product_id")
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "market_trade missing product_id")
                        })?;
                    let price = parse_q_value(
                        ORIGIN,
                        channel,
                        "trade.price",
                        tr.get("price").ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "market_trade missing price")
                        })?,
                    )?;
                    let qty = parse_q_value(
                        ORIGIN,
                        channel,
                        "trade.size",
                        tr.get("size").ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "market_trade missing size")
                        })?,
                    )?;
                    let trade_id = match tr.get("trade_id").and_then(Value::as_str) {
                        Some(s) => s.to_owned(),
                        None => String::new(),
                    };
                    let side = match tr.get("side").and_then(Value::as_str) {
                        Some("BUY") => Some(Side::Buy),
                        Some("SELL") => Some(Side::Sell),
                        None | Some("" | "UNKNOWN_ORDER_SIDE") => None,
                        Some(other) => {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                format!("unexpected Coinbase market_trade side {other:?}"),
                            ))
                        }
                    };
                    events.push(Event::TradePrint {
                        origin: ORIGIN.to_owned(),
                        listing: listing(pid),
                        side,
                        price,
                        qty,
                        trade_id,
                    });
                }
            }
            Ok(events)
        }
        "status" => {
            let ev_list = val
                .get("events")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "status missing events"))?;
            for ev in ev_list {
                if let Some(prods) = ev.get("products").and_then(Value::as_array) {
                    for p in prods {
                        let Some(pid) = p.get("id").and_then(Value::as_str) else {
                            continue;
                        };
                        let st = p.get("status").and_then(Value::as_str).ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "status product missing status")
                        })?;
                        let kind = match st {
                            "online" => LifecycleKind::Activated,
                            "delisted" | "internal" => LifecycleKind::Closed,
                            "offline" | "limit_only" | "post_only" | "cancel_only" => {
                                LifecycleKind::Halted
                            }
                            other => {
                                return Err(DecodeError::new(
                                    ORIGIN,
                                    channel,
                                    format!("unexpected Coinbase product status {other:?}"),
                                ))
                            }
                        };
                        events.push(Event::LifecycleSignal {
                            origin: ORIGIN.to_owned(),
                            target: listing(pid),
                            kind,
                            detail: st.to_owned(),
                            effective_at: None,
                        });
                    }
                }
            }
            Ok(events)
        }
        "error" => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("Coinbase WS error frame: {val}"),
        )),
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled Coinbase WS channel {other:?}"),
        )),
    }
}

fn decode_ws_user(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    if val.get("type").and_then(Value::as_str) == Some("error") {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("Coinbase user WS error: {val}"),
        ));
    }
    let ws_channel = val
        .get("channel")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "user WS message missing channel"))?;
    let mut events = Vec::new();
    match ws_channel {
        "subscriptions" | "heartbeats" => Ok(events),
        "user" => {
            let ev_list = val
                .get("events")
                .and_then(Value::as_array)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "user channel missing events"))?;
            for ev in ev_list {
                if let Some(orders) = ev.get("orders").and_then(Value::as_array) {
                    for o in orders {
                        if let Some(oe) = parse_order_object(channel, account, o)? {
                            events.push(oe);
                        }
                    }
                }
                if let Some(pos_obj) = ev.get("positions").filter(|v| v.is_object()) {
                    if let Some(exp) = pos_obj
                        .get("expiring_futures_positions")
                        .and_then(Value::as_array)
                    {
                        for p in exp {
                            let Some(pid) = p.get("product_id").and_then(Value::as_str) else {
                                continue;
                            };
                            let raw_cnt = match p.get("number_of_contracts").filter(|v| {
                                !v.is_null() && !matches!(v, Value::String(s) if s.is_empty())
                            }) {
                                Some(v) => {
                                    parse_q_value(ORIGIN, channel, "number_of_contracts", v)?
                                }
                                None => Q::zero(),
                            };
                            let qty = match p.get("side").and_then(Value::as_str) {
                                Some("SHORT") => raw_cnt.neg(),
                                Some("LONG") | None => raw_cnt,
                                Some(other) => {
                                    return Err(DecodeError::new(
                                        ORIGIN,
                                        channel,
                                        format!(
                                            "unexpected Coinbase user WS position side {other:?}"
                                        ),
                                    ))
                                }
                            };
                            let cost_basis = match p.get("entry_vwap").filter(|v| {
                                !v.is_null() && !matches!(v, Value::String(s) if s.is_empty())
                            }) {
                                Some(v) => Some(parse_q_value(ORIGIN, channel, "entry_vwap", v)?),
                                None => None,
                            };
                            let unrealized_pnl = match p.get("unrealized_pnl").filter(|v| {
                                !v.is_null() && !matches!(v, Value::String(s) if s.is_empty())
                            }) {
                                Some(v) => {
                                    Some(parse_q_value(ORIGIN, channel, "unrealized_pnl", v)?)
                                }
                                None => None,
                            };
                            events.push(Event::PositionAttested {
                                origin: ORIGIN.to_owned(),
                                account: format!("{account}:fcm"),
                                asset: Some(usd_asset()),
                                listing: listing(pid),
                                qty,
                                cost_basis,
                                realized_pnl: None,
                                unrealized_pnl,
                            });
                        }
                    }
                }
            }
            Ok(events)
        }
        "futures_balance_summary" => {
            let ev_list = val.get("events").and_then(Value::as_array).ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "futures_balance_summary missing events")
            })?;
            for ev in ev_list {
                let Some(fcm) = ev.get("fcm_balance_summary").filter(|v| v.is_object()) else {
                    continue;
                };
                let total_cash = match fcm
                    .get("total_usd_balance")
                    .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "total_usd_balance", v)?),
                    None => None,
                };
                let available = match fcm
                    .get("futures_buying_power")
                    .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "futures_buying_power", v)?),
                    None => None,
                };
                if total_cash.is_some() || available.is_some() {
                    events.push(Event::BalanceAttested {
                        origin: ORIGIN.to_owned(),
                        account: format!("{account}:fcm"),
                        asset: usd_asset(),
                        total_cash,
                        available,
                        hold: None,
                        net_liquidation: None,
                    });
                }
            }
            Ok(events)
        }
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled Coinbase user WS channel {other:?}"),
        )),
    }
}
