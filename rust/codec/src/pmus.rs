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

use exact::name::{Agreement, Asset, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::{
    AccountFact, Event, FeePostingInputs, LifecycleKind, PositionFact, PostingInputs, RfqAction,
    TermRole,
};

use crate::DecodeError;
use crate::num::{parse_q_value, parse_rfc3339, usd_asset, usd_per_contract};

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
        "rest/events" | "rest/events_open" | "rest/events_closed" | "rest/markets" => {
            decode_events_or_markets(channel, &val)
        }
        "rest/book" => decode_rest_book(channel, stream_id, &val),
        "rest/orders" | "rest/order" => decode_orders(channel, account, &val),
        "rest/positions" => decode_positions(channel, account, &val),
        "rest/incentives" => decode_incentives(channel, &val),
        "rest/settlement" => decode_settlement(channel, &val),
        "ws/markets" => decode_ws_markets(channel, stream_id, &val),
        "ws/private" => decode_ws_private(channel, account, &val),
        other => Err(DecodeError::new(
            ORIGIN,
            other,
            format!("unsupported PMUS channel {other:?}"),
        )),
    }
}

fn decode_settlement(channel: &str, value: &Value) -> Result<Vec<Event>, DecodeError> {
    let slug = value
        .get("slug")
        .and_then(Value::as_str)
        .filter(|slug| !slug.is_empty())
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "settlement missing market slug"))?;
    let payout = parse_q_value(
        ORIGIN,
        channel,
        "settlement",
        value
            .get("settlement")
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "settlement missing value"))?,
    )?;
    Ok(vec![Event::Determination {
        listing: listing(slug),
        value: payout,
        unit: usd_per_contract(),
        basis: None,
        label: "settled".to_owned(),
        preliminary: false,
        stated_underlying: None,
    }])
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
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing activities array",
        ));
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
                let ex = tr.get(ex_key).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, format!("missing {ex_key}"))
                })?;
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
                        ));
                    }
                };
                let cash_direction =
                    if matches!(intent, "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT") {
                        Q::one().neg()
                    } else {
                        Q::one()
                    };
                let position_direction = match side {
                    Side::Buy => Q::one(),
                    Side::Sell => Q::one().neg(),
                };
                let no_contract =
                    if matches!(intent, "ORDER_INTENT_BUY_SHORT" | "ORDER_INTENT_SELL_SHORT") {
                        Q::one()
                    } else {
                        Q::zero()
                    };
                let occurrence_id =
                    crate::accounting::identity(&[ORIGIN, account, "execution", ex_id]);
                let principal_inputs = PostingInputs {
                    occurrence_id,
                    record_id: ex_id.to_owned(),
                    posting_id: format!("trade_p:{ex_id}"),
                    kind: "execution_principal".to_owned(),
                    listing: listing(slug),
                    inputs: vec![
                        ("quantity".to_owned(), qty.clone()),
                        ("yes_price".to_owned(), price.clone()),
                        ("cash_direction".to_owned(), cash_direction),
                        ("position_direction".to_owned(), position_direction),
                        ("no_contract".to_owned(), no_contract),
                    ],
                    effective_at: effective_at.clone(),
                    order_id: Some(order_id.to_owned()),
                };
                let mut position_inputs = principal_inputs.clone();
                position_inputs.posting_id = format!("position:{ex_id}");
                position_inputs.kind = "execution_position".to_owned();
                if let Some(executed_at) = effective_at.as_ref() {
                    events.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: account.to_owned(),
                        asset: usd_asset(),
                        fact: AccountFact::ExecutionFeeAssessment {
                            assessment: Box::new(view::ExecutionFeeAssessment {
                                occurrence_id: crate::accounting::identity(&[
                                    ORIGIN,
                                    account,
                                    "execution-fee",
                                    ex_id,
                                ]),
                                record_id: ex_id.to_owned(),
                                posting_id: format!("trade_f:{ex_id}"),
                                order_id: order_id.to_owned(),
                                listing: listing(slug),
                                assessed_fee: fee.clone(),
                                executed_at: executed_at.clone(),
                            }),
                        },
                    });
                }
                if let (Some(inserted), Some(executed_at), Some(cumulative)) = (
                    ex.get("order")
                        .and_then(|order| order.get("insertTime"))
                        .and_then(Value::as_str),
                    effective_at.as_ref(),
                    ex.get("order").and_then(|order| order.get("cumQuantity")),
                ) {
                    let terms_at = parse_rfc3339(ORIGIN, inserted).ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "invalid native order insertion time")
                    })?;
                    let cumulative_quantity =
                        parse_q_value(ORIGIN, channel, "order.cumQuantity", cumulative)?;
                    let mut context = vec![("native_intent".to_owned(), intent.to_owned())];
                    if ex
                        .get("order")
                        .and_then(|order| order.get("manualOrderIndicator"))
                        .and_then(Value::as_str)
                        == Some("MANUAL_ORDER_INDICATOR_AUTOMATIC")
                    {
                        context.push(("order_entry".to_owned(), "api".to_owned()));
                    }
                    if tr
                        .get("comboLegDetails")
                        .and_then(Value::as_array)
                        .is_some_and(Vec::is_empty)
                    {
                        context.push(("product_kind".to_owned(), "straight".to_owned()));
                    }
                    events.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: account.to_owned(),
                        asset: usd_asset(),
                        fact: AccountFact::FeePostingInputs {
                            posting: Box::new(FeePostingInputs {
                                occurrence_id: crate::accounting::identity(&[
                                    ORIGIN,
                                    account,
                                    "execution-fee",
                                    ex_id,
                                ]),
                                record_id: ex_id.to_owned(),
                                posting_id: format!("trade_f:{ex_id}"),
                                order_id: order_id.to_owned(),
                                listing: listing(slug),
                                role: if is_agg {
                                    TermRole::Taker
                                } else {
                                    TermRole::Maker
                                },
                                terms_at,
                                executed_at: executed_at.clone(),
                                cumulative_quantity: Some(cumulative_quantity),
                                quantity: qty.clone(),
                                native_price: price.clone(),
                                yes_price: price.clone(),
                                outlay_price: if matches!(
                                    intent,
                                    "ORDER_INTENT_BUY_SHORT" | "ORDER_INTENT_SELL_SHORT"
                                ) {
                                    Q::one().sub(&price)
                                } else {
                                    price.clone()
                                },
                                is_buy: matches!(
                                    intent,
                                    "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT"
                                ),
                                context,
                            }),
                        },
                    });
                }
                if let Some(mkt) = tr.get("market").filter(|m| m.is_object()) {
                    if mkt.get("slug").and_then(Value::as_str).is_some() {
                        push_pmus_market(channel, &mut events, mkt)?;
                    }
                }
                if let Some(currency) = quote_currency(
                    channel,
                    [
                        tr.get("price"),
                        ex.get("lastPx"),
                        ex.get("order").and_then(|order| order.get("price")),
                    ]
                    .into_iter()
                    .flatten(),
                )? {
                    events.push(Event::AgreementTerms {
                        agreement: listing(slug),
                        params: vec![currency],
                    });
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
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::Posting {
                        listing: listing(slug),
                        posting_id: format!("position:{ex_id}"),
                        quantity: match side {
                            Side::Buy => qty,
                            Side::Sell => qty.neg(),
                        },
                    },
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    fact: AccountFact::PostingInputs {
                        posting: principal_inputs,
                    },
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::PostingInputs {
                        posting: position_inputs,
                    },
                });
            }
            "ACTIVITY_TYPE_POSITION_RESOLUTION" => {
                let pr = a.get("positionResolution").ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "missing positionResolution")
                })?;
                let slug = pr
                    .get("marketSlug")
                    .and_then(Value::as_str)
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "resolution missing nonempty marketSlug")
                    })?;
                let update_time = pr
                    .get("updateTime")
                    .and_then(Value::as_str)
                    .filter(|value| !value.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "resolution missing nonempty updateTime")
                    })?;
                let effective_at = Some(parse_rfc3339(ORIGIN, update_time).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "resolution invalid updateTime")
                })?);
                // PositionResolution publishes no resolution ID. Its tradeId is an associated
                // trade and can be empty; use the exact native market and resolution timestamp
                // together with any nonempty trade ID. The tuple preserves field boundaries,
                // while a changed quantity under this identity remains a ledger conflict.
                let trade_id = pr
                    .get("tradeId")
                    .and_then(Value::as_str)
                    .filter(|value| !value.is_empty());
                let record_id =
                    serde_json::to_string(&(slug, update_time, trade_id)).map_err(|err| {
                        DecodeError::new(ORIGIN, channel, format!("resolution identity: {err}"))
                    })?;
                let before = pr
                    .get("beforePosition")
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing beforePosition"))?;
                let net_val = before
                    .get("netPositionDecimal")
                    .or_else(|| before.get("netPosition"))
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "missing netPositionDecimal")
                    })?;
                let net = parse_q_value(ORIGIN, channel, "netPositionDecimal", net_val)?;
                let after = pr.get("afterPosition").ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "resolution missing afterPosition")
                })?;
                let after_qty = parse_q_value(
                    ORIGIN,
                    channel,
                    "afterPosition.netPositionDecimal",
                    after
                        .get("netPositionDecimal")
                        .or_else(|| after.get("netPosition"))
                        .ok_or_else(|| {
                            DecodeError::new(ORIGIN, channel, "resolution missing after quantity")
                        })?,
                )?;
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
                let resolution_id = crate::accounting::identity(&[
                    ORIGIN,
                    account,
                    "position-resolution",
                    &record_id,
                ]);
                let cash_posting_id = format!("res:{resolution_id}");
                let position_posting_id = format!("resolution:{resolution_id}");
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: cash_posting_id.clone(),
                    amount: net.mul(&yes_px),
                    kind: "position_resolution".to_owned(),
                    effective_at: effective_at.clone(),
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    fact: AccountFact::PostingInputs {
                        posting: PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                account,
                                "cash-resolution",
                                &record_id,
                            ]),
                            record_id: record_id.clone(),
                            posting_id: cash_posting_id,
                            kind: "settlement_cash".to_owned(),
                            listing: listing(slug),
                            inputs: vec![
                                ("quantity".to_owned(), net.clone()),
                                ("settlement_price".to_owned(), yes_px.clone()),
                            ],
                            effective_at: effective_at.clone(),
                            order_id: None,
                        },
                    },
                });
                events.push(Event::Determination {
                    listing: listing(slug),
                    value: yes_px,
                    unit: usd_per_contract(),
                    basis: None,
                    label: "resolved".to_owned(),
                    preliminary: false,
                    stated_underlying: None,
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::Posting {
                        listing: listing(slug),
                        posting_id: position_posting_id.clone(),
                        quantity: after_qty.sub(&net),
                    },
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::PostingInputs {
                        posting: PostingInputs {
                            occurrence_id: resolution_id,
                            record_id,
                            posting_id: position_posting_id,
                            kind: "settlement_position".to_owned(),
                            listing: listing(slug),
                            inputs: vec![
                                ("before_quantity".to_owned(), net),
                                ("after_quantity".to_owned(), after_qty),
                            ],
                            effective_at,
                            order_id: None,
                        },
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
                        ));
                    }
                };
                // The authenticated transfer occurrence states the cash actually credited,
                // advanced, or withdrawn. It is the cause of the balance change, unlike an
                // execution commission whose amount must be derived from its separate fee law.
                let transaction_amount = raw_amount.clone();
                let amount = if kind == "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL" {
                    raw_amount.neg()
                } else {
                    raw_amount
                };
                let direction = if kind == "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL" {
                    Q::one().neg()
                } else {
                    Q::one()
                };
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("abc:{tx_id}"),
                    amount,
                    kind: kind.to_owned(),
                    effective_at: effective_at.clone(),
                });
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    fact: AccountFact::PostingInputs {
                        posting: PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                account,
                                "balance-change",
                                tx_id,
                            ]),
                            record_id: tx_id.to_owned(),
                            posting_id: format!("abc:{tx_id}"),
                            kind: "cash_transfer".to_owned(),
                            listing: Agreement::of(Scoped::of(
                                b"polymarket-us account",
                                account.as_bytes(),
                            )),
                            inputs: vec![
                                ("transaction_amount".to_owned(), transaction_amount),
                                ("cash_direction".to_owned(), direction),
                            ],
                            effective_at,
                            order_id: None,
                        },
                    },
                });
            }
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unsupported PMUS activity type {other:?}"),
                ));
            }
        }
    }
    Ok(events)
}

/// Money objects carry their denomination independently of their numeric value. A missing
/// currency supplies no declaration; competing currencies in one native contract frame reject.
fn quote_currency<'a>(
    channel: &str,
    quotes: impl Iterator<Item = &'a Value>,
) -> Result<Option<Param>, DecodeError> {
    let mut currency: Option<&str> = None;
    for quote in quotes {
        let Some(declared) = quote.get("currency").filter(|v| !v.is_null()) else {
            continue;
        };
        let declared = declared
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid native quote currency"))?;
        if currency.is_some_and(|previous| previous != declared) {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "conflicting native quote currencies",
            ));
        }
        currency = Some(declared);
    }
    Ok(currency.map(|currency| Param {
        quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
        value: ParamValue::Asset {
            asset: Asset::of(Scoped::of(b"asset", currency.as_bytes())),
        },
    }))
}

fn book_quote_currency(channel: &str, book: &Value) -> Result<Option<Param>, DecodeError> {
    let quotes = ["bids", "offers"]
        .into_iter()
        .filter_map(|side| book.get(side).and_then(Value::as_array))
        .flatten()
        .flat_map(|level| {
            ["px", "price"]
                .into_iter()
                .filter_map(move |field| level.get(field))
        });
    quote_currency(channel, quotes)
}

fn book_currency_event(channel: &str, book: &Value, slug: &str) -> Result<Vec<Event>, DecodeError> {
    Ok(match book_quote_currency(channel, book)? {
        Some(currency) => vec![Event::AgreementTerms {
            agreement: listing(slug),
            params: vec![currency],
        }],
        None => Vec::new(),
    })
}

fn push_pmus_market(channel: &str, events: &mut Vec<Event>, m: &Value) -> Result<(), DecodeError> {
    let slug = m
        .get("slug")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "market missing slug"))?;
    let mut params = Vec::new();
    let quotes = ["bestBidQuote", "bestAskQuote"]
        .into_iter()
        .filter_map(|field| m.get(field))
        .chain(
            m.get("marketSides")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|side| side.get("quote")),
        );
    if let Some(currency) = quote_currency(channel, quotes)? {
        params.push(currency);
    }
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

fn decode_rest_book(channel: &str, stream_id: u64, val: &Value) -> Result<Vec<Event>, DecodeError> {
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
    let mut events = book_currency_event(channel, md, slug)?;
    events.push(Event::BookSnapshot {
        origin: ORIGIN.to_owned(),
        stream_id,
        listing: listing(slug),
        extent: BookExtent::Full,
        bids,
        asks,
        sequence: None,
    });
    Ok(events)
}

fn decode_orders(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut list: Vec<&Value> = Vec::new();
    if channel == "rest/orders" && val.get("orders").and_then(Value::as_array).is_none() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "order inventory response missing orders array",
        ));
    }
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
                ));
            }
            None => match o.get("side").and_then(Value::as_str) {
                Some("ORDER_SIDE_BUY") => Side::Buy,
                Some("ORDER_SIDE_SELL") => Side::Sell,
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected PMUS order side {other:?}"),
                    ));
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
        if let Some(currency) = quote_currency(channel, o.get("price").into_iter())? {
            events.push(Event::AgreementTerms {
                agreement: listing(slug),
                params: vec![currency],
            });
        }
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(slug),
            order_id: order_id.to_owned(),
            client_order_id,
            side,
            context: match o.get("intent").and_then(Value::as_str) {
                Some(intent) => vec![
                    ("native_intent".to_owned(), intent.to_owned()),
                    ("native_price_field".to_owned(), "price".to_owned()),
                ],
                None => Vec::new(),
            },
            limit,
            size: view::OrderSize::for_listing(qty, &(listing(slug))),
            filled: (filled).map(|amount| view::OrderSize::for_listing(amount, &(listing(slug)))),
            terminal,
            status,
        });
    }
    Ok(events)
}

/// Per-position attestations are facts of each page. A terminal page alone is deliberately not
/// promoted to a complete inventory: acquisition must establish the entire pagination scope.
fn decode_positions(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    if let Some(pos_map) = val.get("positions").and_then(Value::as_object) {
        for (slug, pos) in pos_map {
            let net_v = pos
                .get("netPositionDecimal")
                .or_else(|| pos.get("netPosition"))
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "position missing netPositionDecimal")
                })?;
            let qty = parse_q_value(ORIGIN, channel, "netPositionDecimal", net_v)?;
            let cost_basis = match pos
                .get("cost")
                .and_then(|c| c.get("value"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "cost.value", v)?),
                None => None,
            };
            let realized_pnl = match pos
                .get("realized")
                .and_then(|c| c.get("value"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "realized.value", v)?),
                None => None,
            };
            events.push(Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: Some(usd_asset()),
                listing: listing(slug),
                qty,
                cost_basis,
                realized_pnl,
                unrealized_pnl: None,
            });
        }
        return Ok(events);
    }
    if let Some(pos_arr) = val.get("positions").and_then(Value::as_array) {
        for pos in pos_arr {
            let slug = pos
                .get("marketSlug")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "position missing marketSlug"))?;
            let net_v = pos
                .get("netPositionDecimal")
                .or_else(|| pos.get("netPosition"))
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "position missing netPositionDecimal")
                })?;
            let qty = parse_q_value(ORIGIN, channel, "netPositionDecimal", net_v)?;
            let cost_basis = match pos
                .get("cost")
                .and_then(|c| c.get("value"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "cost.value", v)?),
                None => None,
            };
            events.push(Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: Some(usd_asset()),
                listing: listing(slug),
                qty,
                cost_basis,
                realized_pnl: None,
                unrealized_pnl: None,
            });
        }
        return Ok(events);
    }
    Err(DecodeError::new(
        ORIGIN,
        channel,
        "missing positions object or array",
    ))
}

fn decode_incentives(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(progs) = val.get("programs").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing programs array"));
    };
    let mut events = Vec::new();
    for prog in progs {
        let Some(slug) = prog.get("marketSlug").and_then(Value::as_str) else {
            continue;
        };
        let Some(periods) = prog.get("timePeriods").and_then(Value::as_array) else {
            continue;
        };
        let mut active_pool = Q::zero();
        let mut target_size: Option<Q> = None;
        let mut max_spread: Option<Q> = None;
        let mut any_active = false;
        for tp in periods {
            if tp.get("status").and_then(Value::as_str) != Some("active") {
                continue;
            }
            any_active = true;
            if let Some(rp) = tp.get("rewardPool").filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, "rewardPool", rp)?;
                active_pool = active_pool.add(&q);
            }
            if target_size.is_none() {
                if let Some(ts) = tp.get("targetSize").filter(|v| !v.is_null()) {
                    target_size = Some(parse_q_value(ORIGIN, channel, "targetSize", ts)?);
                }
            }
            if max_spread.is_none() {
                if let Some(ms) = tp.get("maxSpread").filter(|v| !v.is_null()) {
                    max_spread = Some(parse_q_value(ORIGIN, channel, "maxSpread", ms)?);
                }
            }
        }
        if any_active {
            let mut params = vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"incentive_reward_pool_usd")),
                value: ParamValue::Scalar { value: active_pool },
            }];
            if let Some(ts) = target_size {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"incentive_target_size")),
                    value: ParamValue::Scalar { value: ts },
                });
            }
            if let Some(ms) = max_spread {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"incentive_max_spread")),
                    value: ParamValue::Scalar { value: ms },
                });
            }
            events.push(Event::AgreementTerms {
                agreement: listing(slug),
                params,
            });
        }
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
        let mut events = book_currency_event(channel, md, slug)?;
        events.push(Event::BookSnapshot {
            origin: ORIGIN.to_owned(),
            stream_id,
            listing: listing(slug),
            extent: BookExtent::Full,
            bids,
            asks,
            sequence: seq,
        });
        if let Some(state_s) = md.get("state").and_then(Value::as_str) {
            let lifecycle = match state_s {
                "MARKET_STATE_SUSPENDED" | "MARKET_STATE_HALTED" => Some(LifecycleKind::Halted),
                "MARKET_STATE_EXPIRED" | "MARKET_STATE_TERMINATED" => Some(LifecycleKind::Closed),
                _ => None,
            };
            if let Some(kind) = lifecycle {
                let effective_at = md
                    .get("transactTime")
                    .and_then(Value::as_str)
                    .and_then(|t| parse_rfc3339("polymarket-us", t));
                events.push(Event::LifecycleSignal {
                    origin: ORIGIN.to_owned(),
                    target: listing(slug),
                    kind,
                    detail: state_s.to_owned(),
                    effective_at,
                });
            }
        }
        return Ok(events);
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
        let mut events = book_currency_event(channel, mdl, slug)?;
        events.push(Event::BookSnapshot {
            origin: ORIGIN.to_owned(),
            stream_id,
            listing: listing(slug),
            extent: BookExtent::Top,
            bids,
            asks,
            sequence: None,
        });
        return Ok(events);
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
                ));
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

fn decode_ws_private(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    if let Some(err) = val.get("error") {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("PMUS private WS error frame: {err}"),
        ));
    }
    if let Some(snap) = val.get("orderSubscriptionSnapshot") {
        if snap.get("orders").is_some() {
            return decode_orders(channel, account, snap);
        }
        return Ok(Vec::new());
    }
    if let Some(upd) = val.get("orderSubscriptionUpdate") {
        let mut events = Vec::new();
        if let Some(exec) = upd.get("execution") {
            if let Some(ord) = exec.get("order").filter(|o| o.is_object()) {
                let mut ord_events =
                    decode_orders(channel, account, &serde_json::json!({ "order": ord }))?;
                events.append(&mut ord_events);
                let ex_type = exec.get("type").and_then(Value::as_str);
                if matches!(
                    ex_type,
                    Some("EXECUTION_TYPE_FILL" | "EXECUTION_TYPE_PARTIAL_FILL")
                ) {
                    if let (Some(ex_id), Some(oid), Some(slug), Some(sh_v), Some(px_v)) = (
                        exec.get("id").and_then(Value::as_str),
                        ord.get("id").and_then(Value::as_str),
                        ord.get("marketSlug").and_then(Value::as_str),
                        exec.get("lastShares").filter(|v| !v.is_null()),
                        exec.get("lastPx")
                            .and_then(|p| p.get("value"))
                            .or_else(|| exec.get("lastPx"))
                            .filter(|v| !v.is_null()),
                    ) {
                        let side = match ord.get("intent").and_then(Value::as_str) {
                            Some("ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_SHORT") => Side::Buy,
                            Some("ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_BUY_SHORT") => Side::Sell,
                            other => {
                                return Err(DecodeError::new(
                                    ORIGIN,
                                    channel,
                                    format!("unexpected PMUS execution order intent {other:?}"),
                                ));
                            }
                        };
                        let qty = parse_q_value(ORIGIN, channel, "lastShares", sh_v)?;
                        let price = parse_q_value(ORIGIN, channel, "lastPx", px_v)?;
                        let fee = match exec
                            .get("commissionNotionalCollected")
                            .and_then(|c| c.get("value"))
                            .filter(|v| !v.is_null())
                        {
                            Some(fv) => parse_q_value(ORIGIN, channel, "commission", fv)?,
                            None => Q::zero(),
                        };
                        events.push(Event::Fill {
                            origin: ORIGIN.to_owned(),
                            account: account.to_owned(),
                            asset: usd_asset(),
                            listing: listing(slug),
                            order_id: oid.to_owned(),
                            trade_id: ex_id.to_owned(),
                            side,
                            price,
                            qty,
                            fee,
                        });
                    }
                }
            }
        }
        return Ok(events);
    }
    if let Some(pos_sub) = val.get("positionSubscription") {
        let slug = pos_sub
            .get("marketSlug")
            .or_else(|| {
                pos_sub
                    .get("afterPosition")
                    .and_then(|p| p.get("marketSlug"))
            })
            .and_then(Value::as_str);
        if let (Some(slug), Some(after)) = (slug, pos_sub.get("afterPosition")) {
            let net_v = after
                .get("netPositionDecimal")
                .or_else(|| after.get("netPosition"))
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "positionSubscription missing netPosition")
                })?;
            let qty = parse_q_value(ORIGIN, channel, "afterPosition.netPosition", net_v)?;
            let cost_basis = match after
                .get("cost")
                .and_then(|c| c.get("value"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "afterPosition.cost", v)?),
                None => None,
            };
            return Ok(vec![Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: Some(usd_asset()),
                listing: listing(slug),
                qty,
                cost_basis,
                realized_pnl: None,
                unrealized_pnl: None,
            }]);
        }
        return Ok(Vec::new());
    }
    if let Some(snap) = val.get("accountBalancesSnapshot") {
        return decode_balances(channel, account, snap);
    }
    if let Some(upd) = val.get("accountBalanceUpdate") {
        if upd.get("balances").is_some() {
            return decode_balances(channel, account, upd);
        }
        if let Some(b) = upd.get("balance").filter(|v| v.is_object()) {
            return decode_balances(channel, account, &serde_json::json!({ "balances": [b] }));
        }
        return Ok(Vec::new());
    }
    if let Some(rfq_ev) = val.get("rfqEvent") {
        if let Some(rt) = rfq_ev.get("rfqTrade").and_then(|x| x.get("trade")) {
            let slug = rt
                .get("symbol")
                .or_else(|| rt.get("marketSlug"))
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "rfqTrade missing symbol"))?;
            let px_v = rt
                .get("price")
                .and_then(|p| p.get("value"))
                .or_else(|| rt.get("price"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "rfqTrade missing price"))?;
            let qty_v = rt
                .get("qtyDecimal")
                .or_else(|| rt.get("quantity"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "rfqTrade missing qtyDecimal"))?;
            let price = parse_q_value(ORIGIN, channel, "rfqTrade.price", px_v)?;
            let qty = parse_q_value(ORIGIN, channel, "rfqTrade.qtyDecimal", qty_v)?;
            let trade_id = match rt.get("tradeId").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => String::new(),
            };
            let side = match rt.get("aggressorSide").and_then(Value::as_str) {
                Some("SIDE_BUY" | "ORDER_SIDE_BUY" | "BUY") => Some(Side::Buy),
                Some("SIDE_SELL" | "ORDER_SIDE_SELL" | "SELL") => Some(Side::Sell),
                None | Some("" | "SIDE_UNSPECIFIED" | "ORDER_SIDE_UNSPECIFIED") => None,
                Some(other) => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected PMUS rfqTrade aggressorSide {other:?}"),
                    ));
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
        for (key, action) in [
            ("rfqCreated", RfqAction::Created),
            ("rfqClosed", RfqAction::Deleted),
            ("rfqExpired", RfqAction::Deleted),
            ("rfqCanceled", RfqAction::Deleted),
            ("quoteCreated", RfqAction::QuoteCreated),
            ("rfqQuoteCreated", RfqAction::QuoteCreated),
            ("quoteAccepted", RfqAction::QuoteAccepted),
            ("rfqExecuted", RfqAction::QuoteExecuted),
        ] {
            if let Some(obj) = rfq_ev.get(key) {
                let inner = match obj
                    .get("rfq")
                    .or_else(|| obj.get("quote"))
                    .filter(|v| v.is_object())
                {
                    Some(v) => v,
                    None => obj,
                };
                let rfq_id = match inner
                    .get("rfqId")
                    .or_else(|| inner.get("id"))
                    .or_else(|| obj.get("rfqId"))
                    .and_then(Value::as_str)
                {
                    Some(s) => s.to_owned(),
                    None => String::new(),
                };
                let mut slug = "";
                if let Some(s) = inner
                    .get("symbol")
                    .or_else(|| inner.get("marketSlug"))
                    .and_then(Value::as_str)
                {
                    slug = s;
                }
                let qty = match inner
                    .get("qtyDecimal")
                    .or_else(|| inner.get("quantity"))
                    .filter(|v| !v.is_null())
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.qty", v)?),
                    None => None,
                };
                let price = match inner
                    .get("price")
                    .and_then(|p| p.get("value"))
                    .or_else(|| inner.get("price"))
                    .filter(|v| !v.is_null())
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.price", v)?),
                    None => None,
                };
                return Ok(vec![Event::RfqSignal {
                    origin: ORIGIN.to_owned(),
                    listing: listing(slug),
                    rfq_id,
                    action,
                    side: None,
                    qty,
                    price,
                }]);
            }
        }
        return Ok(Vec::new());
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
        format!("unhandled PMUS private WS message: {val}"),
    ))
}
