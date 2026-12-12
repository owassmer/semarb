//! Typed Coinbase Advanced Trade REST v3, v2 Transactions, and WebSocket decoders.
//!
//! Exact tie-out realized from `rows/evidence/fixtures/coinbase/account/usd_order_settlement.json`:
//! - USD v2 account transactions (`status == "completed"`) post `amount.amount`.
//! - Advanced Trade `fills` with `size_in_quote == true` post `-commission` once per fill in the
//!   product's quote asset (`keeperQuoteFeeOnce`) and convert quote `size` to base `size / price`.
//! - `accounts` attest `total_cash = available + hold`, `available`, and `hold` across all assets.
//! - `ws/advanced` `l2_data` emits atomic `Event::BookUpdates` batches with `LevelOp::SetLevel`
//!   (`0` removes level); `ticker` updates orthogonal `BookExtent::Top` quotes without touching L2.

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::{Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use serde_json::Value;
use view::{Event, LevelOp, LevelUpdate, LifecycleKind, OrderIntent, ReconciliationWindow};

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
        "rest/accounts" => decode_accounts(channel, account, &val),
        "rest/products" | "rest/product" => decode_products(channel, &val),
        "rest/fills" => decode_fills(channel, account, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "rest/transactions" => decode_transactions(channel, account, &val),
        "rest/transaction_summary" => decode_transaction_summary(channel, account, &val),
        "rest/fcm_balance" | "rest/balance_summary" => decode_fcm_balance(channel, account, &val),
        "rest/cfm_positions" => decode_cfm_positions(channel, account, &val),
        "rest/cfm_margin_window" => decode_cfm_margin_window(channel, account, &val),
        "rest/cfm_sweeps" => decode_cfm_sweeps(channel, account, &val),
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

fn is_cde_product(product_id: &str) -> bool {
    product_id
        .rsplit_once('-')
        .is_some_and(|(_, suffix)| suffix == "CDE")
}

fn push_fcm_summary_terms(
    channel: &str,
    summary: &Value,
    nested_value: bool,
    params: &mut Vec<Param>,
) -> Result<(), DecodeError> {
    for (json_key, param_code) in [
        ("futures_buying_power", b"futures_buying_power".as_slice()),
        ("total_usd_balance", b"total_usd_balance".as_slice()),
        ("cbi_usd_balance", b"cbi_usd_balance".as_slice()),
        ("cfm_usd_balance", b"cfm_usd_balance".as_slice()),
        (
            "total_open_orders_hold_amount",
            b"total_open_orders_hold_amount".as_slice(),
        ),
        ("unrealized_pnl", b"unrealized_pnl".as_slice()),
        ("daily_realized_pnl", b"daily_realized_pnl".as_slice()),
        ("initial_margin", b"initial_margin".as_slice()),
        ("available_margin", b"available_margin".as_slice()),
        ("liquidation_threshold", b"liquidation_threshold".as_slice()),
        (
            "liquidation_buffer_amount",
            b"liquidation_buffer_amount".as_slice(),
        ),
        (
            "liquidation_buffer_percentage",
            b"liquidation_buffer_percentage".as_slice(),
        ),
    ] {
        let raw = if nested_value && json_key != "liquidation_buffer_percentage" {
            summary.get(json_key).and_then(|v| v.get("value"))
        } else {
            summary.get(json_key)
        };
        if let Some(v) = raw.filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty())) {
            let q = parse_q_value(ORIGIN, channel, json_key, v)?;
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", param_code)),
                value: ParamValue::Scalar { value: q },
            });
        }
    }
    Ok(())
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
    let fcm_account = format!("{account}:fcm");
    let fcm_scope = Agreement::of(Scoped::of(b"fcm", b"balance_summary"));
    if summary.is_null() {
        return Ok(vec![Event::AccountTerms {
            origin: ORIGIN.to_owned(),
            account: fcm_account,
            scope: fcm_scope,
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"fcm_account_status")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"coinbase fcm_status", b"inactive")),
                },
            }],
        }]);
    }
    let mut events = Vec::new();
    let mut params = vec![Param {
        quantity: Quantity::of(Scoped::of(b"term", b"fcm_account_status")),
        value: ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"coinbase fcm_status", b"active")),
        },
    }];
    push_fcm_summary_terms(channel, summary, true, &mut params)?;
    events.push(Event::AccountTerms {
        origin: ORIGIN.to_owned(),
        account: fcm_account.clone(),
        scope: fcm_scope,
        params,
    });
    // Per Coinbase OpenAPI (`GetFCMBalanceSummaryResponse`):
    // - `total_usd_balance` = CBI spot USD + CFM USD (combined!)
    // - `futures_buying_power` = cross-collateralized CBI USD + USDC + CFM USD
    // - `cfm_usd_balance` = strictly segregated CFTC futures USD NOT in spot wallets.
    // Attest ONLY `cfm_usd_balance` onto `{account}:fcm` to guarantee zero spot/FCM double-counting.
    let cfm_cash = match summary
        .get("cfm_usd_balance")
        .and_then(|v| v.get("value"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        Some(v) => Some(parse_q_value(ORIGIN, channel, "cfm_usd_balance", v)?),
        None => None,
    };
    if cfm_cash.is_some() {
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: fcm_account,
            asset: usd_asset(),
            total_cash: cfm_cash,
            available: None,
            hold: None,
            net_liquidation: None,
        });
    }
    Ok(events)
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
    if let Some(fpd) = p.get("future_product_details").filter(|v| v.is_object()) {
        if let Some(cs) = fpd.get("contract_size").filter(|v| !v.is_null()) {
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
        if let Some(exp) = fpd
            .get("contract_expiry")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            if let Some(inst) = parse_rfc3339(ORIGIN, exp) {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"contract_expiry")),
                    value: ParamValue::Instant { value: inst },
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
        let base_qty = if size_in_quote {
            match &price {
                Q::Of {
                    sign: Sign::Pos,
                    size: px_pos,
                } => raw_size.over(Sign::Pos, px_pos),
                Q::Zero
                | Q::Of {
                    sign: Sign::Neg, ..
                } => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "size_in_quote fill requires positive price",
                    ))
                }
            }
        } else {
            raw_size
        };
        let fee = match f.get("commission") {
            Some(v) if !v.is_null() => parse_q_value(ORIGIN, channel, "commission", v)?,
            _ => return Err(DecodeError::new(ORIGIN, channel, "fill missing commission")),
        };
        let effective_at = f
            .get("trade_time")
            .and_then(Value::as_str)
            .and_then(|t| parse_rfc3339("coinbase", t));

        // Route US CFTC `-CDE` futures fills strictly to `{account}:fcm` so futures commissions
        // and fills never pollute the spot `{account}` ledger.
        let fill_account = if is_cde_product(product_id) {
            format!("{account}:fcm")
        } else {
            account.to_owned()
        };

        // `keeperQuoteFeeOnce`: Coinbase v2 transactions omit quote-sized fill commissions, so
        // post `-commission` strictly when `size_in_quote == true` in the product's quote asset.
        if size_in_quote && !fee.is_zero() {
            events.push(Event::AccountEvidence{origin:ORIGIN.to_owned(),account:fill_account.clone(),asset:quote_asset.clone(),
                fact:view::AccountFact::ExecutionPosting{order_id:order_id.to_owned(),trade_id:trade_id.to_owned(),posting_id:format!("cb_fee:{trade_id}")}});
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: fill_account.clone(),
                asset: quote_asset.clone(),
                posting_id: format!("cb_fee:{trade_id}"),
                amount: fee.neg(),
                kind: "commission".to_owned(),
                effective_at: effective_at.clone(),
            });
        }
        let pos_dir = match side {
            Side::Buy => Q::one(),
            Side::Sell => Q::one().neg(),
        };
        let pos_id = format!("position:{trade_id}");
        events.push(Event::PositionEvidence {
            origin: ORIGIN.to_owned(),
            account: fill_account.clone(),
            fact: view::PositionFact::Posting {
                listing: listing(product_id),
                posting_id: pos_id.clone(),
                quantity: base_qty.mul(&pos_dir),
            },
        });
        events.push(Event::PositionEvidence {
            origin: ORIGIN.to_owned(),
            account: fill_account.clone(),
            fact: view::PositionFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[
                        ORIGIN,
                        &fill_account,
                        "fill",
                        trade_id,
                    ]),
                    record_id: trade_id.to_owned(),
                    posting_id: pos_id,
                    kind: "execution_position".to_owned(),
                    listing: listing(product_id),
                    inputs: vec![
                        ("quantity".to_owned(), base_qty.clone()),
                        ("position_direction".to_owned(), pos_dir),
                    ],
                    effective_at,
                    order_id: Some(order_id.to_owned()),
                },
            },
        });
        events.push(Event::Fill {
            origin: ORIGIN.to_owned(),
            account: fill_account,
            asset: quote_asset,
            listing: listing(product_id),
            order_id: order_id.to_owned(),
            trade_id: trade_id.to_owned(),
            side,
            intent: OrderIntent::from_two_way_side(side),
            price,
            qty: base_qty,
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
    }
    Ok(events)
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
        "FILLED" | "CANCELLED" | "EXPIRED" | "FAILED" | "CANCEL_QUEUED"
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
    if let Some(lp) = o
        .get("limit_price")
        .or_else(|| o.get("avg_price"))
        .or_else(|| o.get("average_filled_price"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        limit = parse_q_value(ORIGIN, channel, "limit_price", lp)?;
    }
    if let Some(cfg) = o.get("order_configuration").and_then(Value::as_object) {
        for inner in cfg.values() {
            if let Some(v) = inner
                .get("limit_price")
                .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
            {
                limit = parse_q_value(ORIGIN, channel, "order_configuration.limit_price", v)?;
            }
            if let Some(v) = inner
                .get("base_size")
                .or_else(|| inner.get("quote_size"))
                .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
            {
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
    let order_account = if is_cde_product(product_id) {
        format!("{account}:fcm")
    } else {
        account.to_owned()
    };
    Ok(Some(Event::OrderState {
        origin: ORIGIN.to_owned(),
        account: order_account,
        asset: asset(&quote_code),
        listing: listing(product_id),
        order_id: order_id.to_owned(),
        client_order_id,
        side,
        intent: OrderIntent::from_two_way_side(side),
        limit,
        qty,
        filled,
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
        return Ok(vec![Event::AccountTerms {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            scope: Agreement::of(Scoped::of(b"fcm", b"margin_window")),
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
        return Ok(vec![Event::AccountTerms {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            scope: Agreement::of(Scoped::of(b"fcm", b"margin_window")),
            params,
        }]);
    }
    Err(DecodeError::new(
        ORIGIN,
        channel,
        "cfm/margin_window missing margin_window or error object",
    ))
}

fn decode_cfm_sweeps(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    if let Some(sweeps) = val.get("sweeps").and_then(Value::as_array) {
        let mut events = Vec::new();
        for sw in sweeps {
            let id = sw
                .get("id")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfm sweep missing id"))?;
            let status = match sw.get("status").and_then(Value::as_str) {
                Some(s) if !s.is_empty() => s,
                _ => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "cfm sweep missing status",
                    ))
                }
            };
            let mut params = vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"sweep_status")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"coinbase sweep_status", status.as_bytes())),
                },
            }];
            if let Some(amt) = sw
                .get("requested_amount")
                .and_then(|v| v.get("value"))
                .filter(|v| !v.is_null())
            {
                let q = parse_q_value(ORIGIN, channel, "requested_amount", amt)?;
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"requested_amount")),
                    value: ParamValue::Scalar { value: q },
                });
            }
            events.push(Event::AccountTerms {
                origin: ORIGIN.to_owned(),
                account: format!("{account}:fcm"),
                scope: Agreement::of(Scoped::of(b"fcm_sweep", id.as_bytes())),
                params,
            });
        }
        events.push(Event::HistoryWindow {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            asset: usd_asset(),
            stream: channel.to_owned(),
            required_streams: vec!["rest/cfm_sweeps".to_owned(), "rest/fills".to_owned()],
            window: ReconciliationWindow::CompleteTraversal,
        });
        return Ok(events);
    }
    if let Some(err_str) = val
        .get("error")
        .or_else(|| val.get("message"))
        .and_then(Value::as_str)
    {
        return Ok(vec![Event::AccountTerms {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            scope: Agreement::of(Scoped::of(b"fcm", b"sweeps")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"fcm_sweeps_error")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"coinbase error", err_str.as_bytes())),
                },
            }],
        }]);
    }
    Err(DecodeError::new(
        ORIGIN,
        channel,
        "cfm/sweeps missing sweeps array or error object",
    ))
}

fn decode_transaction_summary(
    channel: &str,
    account: &str,
    val: &Value,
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
    Ok(vec![Event::AccountTerms {
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        scope: Agreement::of(Scoped::of(b"account", b"terms")),
        params,
    }])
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
        let tx_posting_id = format!("cb_tx:{id}");
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            posting_id: tx_posting_id.clone(),
            amount: amt.clone(),
            kind,
            effective_at: effective_at.clone(),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[
                        ORIGIN,
                        account,
                        "transaction",
                        id,
                    ]),
                    record_id: id.to_owned(),
                    posting_id: tx_posting_id,
                    kind: "cash_transaction".to_owned(),
                    listing: Agreement::of(Scoped::of(b"coinbase account", account.as_bytes())),
                    inputs: vec![("instructed_amount".to_owned(), amt)],
                    effective_at,
                    order_id: None,
                },
            },
        });
    }
    Ok(events)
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
                    let event_ts = tr
                        .get("time")
                        .and_then(Value::as_str)
                        .and_then(|s| parse_rfc3339(ORIGIN, s));
                    events.push(Event::TradePrint {
                        origin: ORIGIN.to_owned(),
                        listing: listing(pid),
                        side,
                        price,
                        qty,
                        trade_id,
                        event_ts,
                        sending_ts: None,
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
            let fcm_account = format!("{account}:fcm");
            let fcm_scope = Agreement::of(Scoped::of(b"fcm", b"balance_summary"));
            for ev in ev_list {
                let Some(fcm) = ev.get("fcm_balance_summary").filter(|v| v.is_object()) else {
                    continue;
                };
                let mut params = Vec::new();
                push_fcm_summary_terms(channel, fcm, false, &mut params)?;
                if !params.is_empty() {
                    events.push(Event::AccountTerms {
                        origin: ORIGIN.to_owned(),
                        account: fcm_account.clone(),
                        scope: fcm_scope.clone(),
                        params,
                    });
                }
                // Attest strictly segregated `cfm_usd_balance` (never combined `total_usd_balance`
                // or cross-collateralized `futures_buying_power`) to avoid spot/FCM double-counting.
                let cfm_cash = match fcm
                    .get("cfm_usd_balance")
                    .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "cfm_usd_balance", v)?),
                    None => None,
                };
                if cfm_cash.is_some() {
                    events.push(Event::BalanceAttested {
                        origin: ORIGIN.to_owned(),
                        account: fcm_account.clone(),
                        asset: usd_asset(),
                        total_cash: cfm_cash,
                        available: None,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_cfm_sweeps_handles_empty_pending_403_and_rejects_malformed() {
        let empty =
            decode("rest/cfm_sweeps", "acct", 0, br#"{"sweeps":[]}"#).expect("empty sweeps");
        assert_eq!(empty.len(), 1);
        assert!(matches!(empty[0], Event::HistoryWindow { .. }));

        let pending = decode(
            "rest/cfm_sweeps",
            "acct",
            0,
            br#"{"sweeps":[{"id":"sw-1","status":"PENDING","requested_amount":{"value":"25.50","currency":"USD"}}]}"#,
        )
        .expect("pending sweep");
        assert_eq!(pending.len(), 2);
        assert!(matches!(pending[0], Event::AccountTerms { .. }));
        assert!(matches!(pending[1], Event::HistoryWindow { .. }));

        let denied = decode(
            "rest/cfm_sweeps",
            "acct",
            0,
            br#"{"error":"PERMISSION_DENIED","message":"no fcm profile"}"#,
        )
        .expect("403 error payload");
        assert_eq!(denied.len(), 1);
        assert!(matches!(denied[0], Event::AccountTerms { .. }));

        assert!(decode("rest/cfm_sweeps", "acct", 0, b"{}").is_err());
    }

    #[test]
    fn decode_fcm_balance_prevents_spot_double_counting_and_routes_cde_fills() {
        // Real post-approval live payload shape (`ledger_00000548.zst`):
        // CBI spot USD = $0.16, segregated CFM USD = $0, cross-margined futures_buying_power = $104.99.
        let rest_live = br#"{"balance_summary":{"futures_buying_power":{"value":"104.99","currency":"USD"},"total_usd_balance":{"value":"0.16","currency":"USD"},"cbi_usd_balance":{"value":"0.16","currency":"USD"},"cfm_usd_balance":{"value":"0","currency":"USD"},"available_margin":{"value":"0.16","currency":"USD"}}}"#;
        let evs = decode("rest/balance_summary", "cb-acct", 0, rest_live).expect("rest fcm");
        assert!(evs.iter().any(|e| matches!(
            e,
            Event::BalanceAttested { account, total_cash: Some(c), available: None, .. }
                if account == "cb-acct:fcm" && c.is_zero()
        )));
        assert!(evs.iter().any(|e| matches!(e, Event::AccountTerms { account, .. } if account == "cb-acct:fcm")));

        let ws_live = br#"{"channel":"futures_balance_summary","events":[{"type":"snapshot","fcm_balance_summary":{"futures_buying_power":"104.99","total_usd_balance":"0.16","cbi_usd_balance":"0.16","cfm_usd_balance":"0"}}]}"#;
        let ws_evs = decode("ws/user", "cb-acct", 0, ws_live).expect("ws fcm");
        assert!(ws_evs.iter().any(|e| matches!(
            e,
            Event::BalanceAttested { account, total_cash: Some(c), available: None, .. }
                if account == "cb-acct:fcm" && c.is_zero()
        )));

        // CDE futures fill MUST route to `{account}:fcm`, not spot `{account}`.
        let cde_fill = br#"{"fills":[{"entry_id":"e1","order_id":"o1","product_id":"BIT-26DEC26-CDE","side":"BUY","price":"85000","size":"1","size_in_quote":false,"commission":"0.50"}]}"#;
        let fill_evs = decode("rest/fills", "cb-acct", 0, cde_fill).expect("cde fill");
        assert!(fill_evs.iter().any(|e| matches!(
            e,
            Event::Fill { account, intent: OrderIntent::BuyLong, .. } if account == "cb-acct:fcm"
        )));
        assert!(fill_evs.iter().any(|e| matches!(
            e,
            Event::PositionEvidence { account, fact: view::PositionFact::PostingInputs { .. }, .. }
                if account == "cb-acct:fcm"
        )));
    }
}
