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
    AccountFact, Event, LifecycleKind, OrderFeeInputs, OrderIntent, PositionFact, PostingInputs,
    RfqAction, RfqDetails, RfqLegSelection, SettlementClaimInput, StatedValue, TermRole,
};

use crate::num::{parse_q_value, parse_rfc3339, usd_asset, usd_per_contract};
use crate::DecodeError;

const ORIGIN: &str = "polymarket-us";

fn listing(slug: &str) -> Agreement {
    Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"polymarket-us source", code.as_bytes()))
}

/// The messages a Polymarket US channel carries, bound by declaration
/// (`"polymarket-us.<name>"`, [`crate::Codecs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    Activities,
    EventsOrMarkets,
    Book,
    Orders,
    Positions,
    Incentives,
    Rfqs,
    WsMarkets,
    WsPrivate,
}

impl Reader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "activities" => Self::Activities,
            "events_or_markets" => Self::EventsOrMarkets,
            "book" => Self::Book,
            "orders" => Self::Orders,
            "positions" => Self::Positions,
            "incentives" => Self::Incentives,
            "rfqs" => Self::Rfqs,
            "ws_markets" => Self::WsMarkets,
            "ws_private" => Self::WsPrivate,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Activities => "activities",
            Self::EventsOrMarkets => "events_or_markets",
            Self::Book => "book",
            Self::Orders => "orders",
            Self::Positions => "positions",
            Self::Incentives => "incentives",
            Self::Rfqs => "rfqs",
            Self::WsMarkets => "ws_markets",
            Self::WsPrivate => "ws_private",
        }
    }
}

/// Decode one Polymarket US payload as the message its declaration names.
pub fn read(
    reader: Reader,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match reader {
        Reader::Activities => decode_activities(channel, account, &val),
        Reader::EventsOrMarkets => decode_events_or_markets(channel, &val),
        Reader::Book => decode_rest_book(channel, stream_id, &val),
        Reader::Orders => decode_orders(channel, account, &val),
        Reader::Positions => decode_positions(channel, account, &val),
        Reader::Incentives => decode_incentives(channel, &val),
        Reader::Rfqs => decode_rfqs(channel, &val),
        Reader::WsMarkets => decode_ws_markets(channel, stream_id, &val),
        Reader::WsPrivate => decode_ws_private(channel, account, stream_id, payload, &val),
    }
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
                // BUY_SHORT -> long NO / short YES (Side::Sell), debits -(cost - fee);
                // SELL_LONG -> sell YES (Side::Sell), credits +(cost + fee);
                // SELL_SHORT -> sell NO / cover short (Side::Buy), credits +(cost + fee).
                let (order_intent, principal_post) = match intent {
                    "ORDER_INTENT_BUY_LONG" => (OrderIntent::BuyLong, cost.sub(&fee).neg()),
                    "ORDER_INTENT_BUY_SHORT" => (OrderIntent::BuyShort, cost.sub(&fee).neg()),
                    "ORDER_INTENT_SELL_LONG" => (OrderIntent::SellLong, cost.add(&fee)),
                    "ORDER_INTENT_SELL_SHORT" => (OrderIntent::SellShort, cost.add(&fee)),
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unsupported PMUS intent {other:?}"),
                        ))
                    }
                };
                let side = order_intent.yes_side();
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
                if let Some(mkt) = tr.get("market").filter(|m| m.is_object()) {
                    if mkt.get("slug").and_then(Value::as_str).is_some() {
                        push_pmus_market(channel, &mut events, mkt, None)?;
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
                    order: None,
                });
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: format!("trade_f:{ex_id}"),
                    amount: fee.neg(),
                    kind: "trade_fee".to_owned(),
                    effective_at: effective_at.clone(),
                    order: None,
                });
                events.push(Event::Fill {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    listing: listing(slug),
                    order_id: order_id.to_owned(),
                    trade_id: ex_id.to_owned(),
                    side,
                    intent: order_intent,
                    price: price.clone(),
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
                            Side::Buy => qty.clone(),
                            Side::Sell => qty.neg(),
                        },
                    },
                });
                let mut maker_fee_inputs = principal_inputs.clone();
                maker_fee_inputs.posting_id = format!("trade_f:{ex_id}");
                maker_fee_inputs.kind = "execution_maker_fee".to_owned();
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    fact: AccountFact::PostingInputs {
                        posting: principal_inputs,
                    },
                });
                if !is_agg {
                    events.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: account.to_owned(),
                        asset: usd_asset(),
                        fact: AccountFact::PostingInputs {
                            posting: maker_fee_inputs,
                        },
                    });
                } else {
                    let native_order = ex.get("order").ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "missing execution order")
                    })?;
                    for (field, expected) in [("intent", intent), ("marketSlug", slug)] {
                        if native_order
                            .get(field)
                            .and_then(Value::as_str)
                            .is_some_and(|actual| actual != expected)
                        {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                format!("conflicting execution order {field}"),
                            ));
                        }
                    }
                    for (field, actual, expected) in [
                        ("lastShares", ex.get("lastShares"), &qty),
                        (
                            "lastPx.value",
                            ex.get("lastPx").and_then(|p| p.get("value")),
                            &price,
                        ),
                        (
                            "commissionSpreadPx.value",
                            ex.get("commissionSpreadPx").and_then(|p| p.get("value")),
                            &price,
                        ),
                    ] {
                        if let Some(actual) = actual.filter(|value| !value.is_null()) {
                            if parse_q_value(ORIGIN, channel, field, actual)? != *expected {
                                return Err(DecodeError::new(
                                    ORIGIN,
                                    channel,
                                    format!("conflicting native execution {field}"),
                                ));
                            }
                        }
                    }
                    let cumulative_quantity = native_order
                        .get("cumQuantity")
                        .filter(|value| !value.is_null())
                        .map(|value| parse_q_value(ORIGIN, channel, "cumQuantity", value))
                        .transpose()?;
                    let fee_currency = ex
                        .get("commissionNotionalCollected")
                        .and_then(|value| value.get("currency"))
                        .and_then(Value::as_str);
                    let total_currency = native_order
                        .get("commissionNotionalTotalCollected")
                        .and_then(|value| value.get("currency"))
                        .and_then(Value::as_str);
                    if [fee_currency, total_currency]
                        .into_iter()
                        .flatten()
                        .any(|currency| currency != "USD")
                    {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            "execution commission currency conflicts with cash coordinate",
                        ));
                    }
                    let mut cumulative_fee = native_order
                        .get("commissionNotionalTotalCollected")
                        .and_then(|value| value.get("value"))
                        .filter(|value| !value.is_null())
                        .map(|value| {
                            parse_q_value(
                                ORIGIN,
                                channel,
                                "commissionNotionalTotalCollected.value",
                                value,
                            )
                        })
                        .transpose()?;
                    if fee_currency.is_none() || total_currency.is_none() {
                        cumulative_fee = None;
                    }
                    let mut context = Vec::new();
                    if let Some(indicator) = native_order
                        .get("manualOrderIndicator")
                        .and_then(Value::as_str)
                    {
                        // The native enum distinguishes manual and system-generated orders.
                        // It does not identify the API/app entry channel required by fee scope.
                        context.push(("manual_order_indicator".to_owned(), indicator.to_owned()));
                    }
                    if let Some(legs) = tr.get("comboLegDetails").and_then(Value::as_array) {
                        context.push((
                            "product_kind".to_owned(),
                            if legs.is_empty() { "straight" } else { "combo" }.to_owned(),
                        ));
                    }
                    events.push(Event::AccountEvidence {
                        origin: ORIGIN.to_owned(),
                        account: account.to_owned(),
                        asset: usd_asset(),
                        fact: AccountFact::OrderFeeInputs(Box::new(OrderFeeInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                account,
                                "execution",
                                ex_id,
                            ]),
                            record_id: ex_id.to_owned(),
                            posting_id: format!("trade_f:{ex_id}"),
                            order_id: order_id.to_owned(),
                            listing: listing(slug),
                            role: Some(TermRole::Taker),
                            context,
                            quantity: qty.clone(),
                            // PMUS states one price per execution (trade.price), the one its
                            // fill and principal posting carry, on every intent.
                            yes_price: price.clone(),
                            outlay_price: price.clone(),
                            cumulative_quantity,
                            cumulative_fee,
                            effective_at: effective_at.clone(),
                        })),
                    });
                }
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
                let short_side = sides
                    .iter()
                    .find(|s| s.get("long").and_then(Value::as_bool) == Some(false))
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing short marketSide"))?;
                let yes_px = parse_q_value(
                    ORIGIN,
                    channel,
                    "marketSides.long.price",
                    long_side.get("price").ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "missing long side price")
                    })?,
                )?;
                let no_px = parse_q_value(
                    ORIGIN,
                    channel,
                    "marketSides.short.price",
                    short_side.get("price").ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, "missing short side price")
                    })?,
                )?;
                let resolution_side = pr
                    .get("side")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| DecodeError::new(ORIGIN, channel, "resolution missing side"))?;
                match resolution_side {
                    "POSITION_RESOLUTION_SIDE_LONG" => {
                        if yes_px != Q::one() || !no_px.is_zero() {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                "POSITION_RESOLUTION_SIDE_LONG contradicts marketSides payout prices",
                            ));
                        }
                    }
                    "POSITION_RESOLUTION_SIDE_SHORT" => {
                        if !yes_px.is_zero() || no_px != Q::one() {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                "POSITION_RESOLUTION_SIDE_SHORT contradicts marketSides payout prices",
                            ));
                        }
                    }
                    "POSITION_RESOLUTION_SIDE_NEUTRAL" => {}
                    other => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            format!("unexpected PMUS resolution side {other:?}"),
                        ))
                    }
                }
                let claim_occurrence_id = crate::accounting::identity(&[
                    ORIGIN,
                    account,
                    "position-resolution-claim",
                    &record_id,
                ]);
                // PositionResolution publishes no keeper cash amount; emit a source-bound
                // `SettlementClaim` (retaining before/after quantities, both YES and NO unit
                // payouts, resolution side, and raw frame identity) rather than fabricating
                // `net * yes_px` independently of the discharged claim's four-way fill history.
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    fact: AccountFact::SettlementClaim(Box::new(SettlementClaimInput {
                        occurrence_id: claim_occurrence_id,
                        record_id: record_id.clone(),
                        posting_id: format!("res:{slug}"),
                        listing: listing(slug),
                        before_quantity: net.clone(),
                        after_quantity: after_qty.clone(),
                        yes_payout: yes_px.clone(),
                        no_payout: no_px,
                        resolution_side: resolution_side.to_owned(),
                        effective_at: effective_at.clone(),
                        stated_cash_amount: None,
                    })),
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
                        posting_id: format!("resolution:{slug}"),
                        quantity: after_qty.sub(&net),
                    },
                });
                events.push(Event::PositionEvidence {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::PostingInputs {
                        posting: PostingInputs {
                            occurrence_id: crate::accounting::identity(&[
                                ORIGIN,
                                account,
                                "position-resolution",
                                &record_id,
                            ]),
                            record_id,
                            posting_id: format!("resolution:{slug}"),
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
                        ))
                    }
                };
                let direction = if kind == "ACTIVITY_TYPE_ACCOUNT_WITHDRAWAL" {
                    Q::one().neg()
                } else {
                    Q::one()
                };
                let amount = raw_amount.mul(&direction);
                let posting_id = format!("abc:{tx_id}");
                events.push(Event::CashPosting {
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    asset: usd_asset(),
                    posting_id: posting_id.clone(),
                    amount,
                    kind: kind.to_owned(),
                    effective_at: effective_at.clone(),
                    order: None,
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
                                "account-balance-change",
                                tx_id,
                            ]),
                            record_id: tx_id.to_owned(),
                            posting_id,
                            kind: "account_balance_change".to_owned(),
                            listing: Agreement::of(Scoped::of(
                                b"polymarket-us account",
                                account.as_bytes(),
                            )),
                            inputs: vec![
                                ("instructed_amount".to_owned(), raw_amount),
                                ("direction".to_owned(), direction),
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
                ))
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

fn parse_money_or_scalar_q(
    channel: &str,
    field: &str,
    val: &Value,
) -> Result<Option<Q>, DecodeError> {
    if val.is_null() {
        return Ok(None);
    }
    let raw = match val.get("value") {
        Some(v) => v,
        None => val,
    };
    if raw.is_null() || matches!(raw, Value::String(s) if s.is_empty()) {
        return Ok(None);
    }
    Ok(Some(parse_q_value(ORIGIN, channel, field, raw)?))
}

/// Extract a canonical non-empty identifier from either a JSON string or unsigned integer (as PMUS
/// serializes parent market `id` as string `"3180461"` and `marketSides[].marketId` as integer
/// `3180461`). Any missing, empty, boolean, float, negative, array, or object value returns `None`.
fn json_id_string(val: Option<&Value>) -> Option<String> {
    match val {
        Some(Value::String(s)) if !s.is_empty() => Some(s.clone()),
        Some(Value::Number(n)) => n.as_u64().map(|u| u.to_string()),
        None
        | Some(
            Value::Null | Value::Bool(_) | Value::String(_) | Value::Array(_) | Value::Object(_),
        ) => None,
    }
}

fn push_pmus_market(
    channel: &str,
    events: &mut Vec<Event>,
    m: &Value,
    membership: Option<&str>,
) -> Result<(), DecodeError> {
    let slug = m
        .get("slug")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "market missing slug"))?;
    let mut params = Vec::new();
    if let Some(id) = membership {
        // A publisher grouping is neither term inheritance nor settlement
        // authority. Keep overlapping memberships distinct in the fold.
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"polymarket-us membership", id.as_bytes())),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"polymarket-us event", id.as_bytes())),
            },
        });
    }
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
    let schedule: &[u8] = if m.get("assetPriceTerms").is_some_and(Value::is_object) {
        b"asset_window"
    } else {
        b"expiration"
    };
    params.push(Param {
        quantity: Quantity::of(Scoped::of(b"term", b"schedule_basis")),
        value: ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"polymarket-us schedule", schedule)),
        },
    });
    // Public declaration timestamps (`startDate`, `endDate`).
    for (json_key, param_code) in [
        ("startDate", b"start_date".as_slice()),
        ("endDate", b"end_date".as_slice()),
    ] {
        if let Some(ts_str) = m
            .get(json_key)
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            if let Some(inst) = parse_rfc3339(ORIGIN, ts_str) {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", param_code)),
                    value: ParamValue::Instant { value: inst },
                });
            }
        }
    }
    // Public `assetPriceTerms` declaration fields (window, source index, target/strike/range,
    // precision). `settlementPrice` is strictly excluded from declaration terms and emitted ONLY
    // on an orthogonal final `Event::Determination` under documented `MARKET_STATUS_RESOLVED`.
    let mut settlement_underlying: Option<StatedValue> = None;
    if let Some(apt) = m.get("assetPriceTerms").filter(|v| v.is_object()) {
        if let Some(mt) = apt
            .get("marketType")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty() && *s != "ASSET_PRICE_MARKET_TYPE_UNSPECIFIED")
        {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", b"asset_price_market_type")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"polymarket-us asset_price_market_type",
                        mt.as_bytes(),
                    )),
                },
            });
        }
        if let Some(asset_obj) = apt.get("asset").filter(|v| v.is_object()) {
            if let Some(sym) = asset_obj
                .get("symbol")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"asset_symbol")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(
                            b"polymarket-us asset_symbol",
                            sym.as_bytes(),
                        )),
                    },
                });
            }
            if let Some(cls) = asset_obj
                .get("assetClass")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty() && *s != "ASSET_CLASS_UNSPECIFIED")
            {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"asset_class")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(
                            b"polymarket-us asset_class",
                            cls.as_bytes(),
                        )),
                    },
                });
            }
        }
        for (json_key, param_code, reg) in [
            (
                "indexSymbol",
                b"index_symbol".as_slice(),
                b"polymarket-us index_symbol".as_slice(),
            ),
            (
                "horizon",
                b"horizon".as_slice(),
                b"polymarket-us horizon".as_slice(),
            ),
            (
                "rangeKind",
                b"range_kind".as_slice(),
                b"polymarket-us range_kind".as_slice(),
            ),
            (
                "direction",
                b"direction".as_slice(),
                b"polymarket-us direction".as_slice(),
            ),
            (
                "assetName",
                b"asset_name".as_slice(),
                b"polymarket-us asset_name".as_slice(),
            ),
            (
                "priceUnit",
                b"price_unit".as_slice(),
                b"polymarket-us price_unit".as_slice(),
            ),
            (
                "contractMonth",
                b"contract_month".as_slice(),
                b"polymarket-us contract_month".as_slice(),
            ),
        ] {
            if let Some(val_s) = apt.get(json_key).and_then(Value::as_str).filter(|s| {
                !s.is_empty()
                    && *s != "ASSET_PRICE_RANGE_KIND_UNSPECIFIED"
                    && *s != "ASSET_PRICE_DIRECTION_UNSPECIFIED"
            }) {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", param_code)),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(reg, val_s.as_bytes())),
                    },
                });
            }
        }
        for (json_key, param_code) in [
            ("windowStart", b"window_start".as_slice()),
            ("windowEnd", b"window_end".as_slice()),
            ("nextWindowStart", b"next_window_start".as_slice()),
        ] {
            if let Some(ts_str) = apt
                .get(json_key)
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                if let Some(inst) = parse_rfc3339(ORIGIN, ts_str) {
                    params.push(Param {
                        quantity: Quantity::of(Scoped::of(b"term", param_code)),
                        value: ParamValue::Instant { value: inst },
                    });
                }
            }
        }
        let mut asset_price_ccy: Option<&str> = None;
        for (json_key, param_code) in [
            ("priceToBeat", b"price_to_beat".as_slice()),
            ("strike", b"strike".as_slice()),
            ("rangeLower", b"range_lower".as_slice()),
            ("rangeUpper", b"range_upper".as_slice()),
            ("priceDecimals", b"price_decimals".as_slice()),
        ] {
            if let Some(raw) = apt.get(json_key) {
                if asset_price_ccy.is_none() {
                    if let Some(ccy) = raw
                        .get("currency")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                    {
                        asset_price_ccy = Some(ccy);
                    }
                }
                if let Some(q) = parse_money_or_scalar_q(channel, json_key, raw)? {
                    params.push(Param {
                        quantity: Quantity::of(Scoped::of(b"term", param_code)),
                        value: ParamValue::Scalar { value: q },
                    });
                }
            }
        }
        if let Some(ccy) = asset_price_ccy {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", b"asset_price_currency")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"polymarket-us asset_price_currency",
                        ccy.as_bytes(),
                    )),
                },
            });
        }
        if let Some(sp) = apt.get("settlementPrice").filter(|v| !v.is_null()) {
            let raw_val = match sp.get("value") {
                Some(v) => v,
                None => sp,
            };
            let sp_ccy = sp
                .get("currency")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty());
            let exponents = exact::decimal::Exponents::UpTo { greatest: 64 };
            match raw_val {
                Value::String(s) => {
                    let trimmed = s.trim();
                    if !trimmed.is_empty() {
                        let text = match sp_ccy {
                            Some(ccy) => format!("{s} {ccy}"),
                            None => s.clone(),
                        };
                        settlement_underlying = Some(StatedValue {
                            text,
                            value: exact::decimal::read(trimmed.as_bytes(), exponents),
                        });
                    }
                }
                Value::Number(n) => {
                    let raw_text = n.to_string();
                    let value = exact::decimal::read(raw_text.as_bytes(), exponents);
                    let text = match sp_ccy {
                        Some(ccy) => format!("{raw_text} {ccy}"),
                        None => raw_text,
                    };
                    settlement_underlying = Some(StatedValue { text, value });
                }
                Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {}
            }
        }
    }
    // Named `marketSides` declarative side identities (strictly descriptive labels, never prices).
    // Reject any array that does not consist of exactly one `long=true` and one `long=false` side
    // (never silently skipping extra sides or sides missing boolean `long`).
    let mut long_side: Option<&Value> = None;
    let mut short_side: Option<&Value> = None;
    let mut sides_valid = false;
    if let Some(sides) = m.get("marketSides").and_then(Value::as_array) {
        sides_valid = sides.len() == 2;
        for side in sides {
            match side.get("long").and_then(Value::as_bool) {
                Some(true) => {
                    if long_side.is_some() {
                        sides_valid = false;
                    } else {
                        long_side = Some(side);
                    }
                }
                Some(false) => {
                    if short_side.is_some() {
                        sides_valid = false;
                    } else {
                        short_side = Some(side);
                    }
                }
                None => {
                    sides_valid = false;
                }
            }
        }
        if sides_valid {
            if let Some(desc) = long_side
                .and_then(|s| s.get("description"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"long_side_description")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(
                            b"polymarket-us side_description",
                            desc.as_bytes(),
                        )),
                    },
                });
            }
            if let Some(desc) = short_side
                .and_then(|s| s.get("description"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"short_side_description")),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(
                            b"polymarket-us side_description",
                            desc.as_bytes(),
                        )),
                    },
                });
            }
        }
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

    // Orthogonal final determination: assert finality ONLY when the issuer explicitly reports
    // `status == "MARKET_STATUS_RESOLVED"` AND `closed == true`, reading payouts strictly from
    // unique complementary named `marketSides` (`long=true` / `long=false`) whose side IDs are
    // present & distinct, whose `marketId` matches the parent market `id`, whose `identifier`
    // (when present) matches `slug`, and whose verbatim side `description`s are non-empty (NEVER
    // synthesizing "Yes"/"No" and NEVER reading positional `outcomes[i]` / `outcomePrices[i]`).
    let issuer_resolved = m.get("status").and_then(Value::as_str) == Some("MARKET_STATUS_RESOLVED")
        && m.get("closed").and_then(Value::as_bool) == Some(true);
    if issuer_resolved && sides_valid {
        if let (Some(ls), Some(ss), Some(parent_id)) =
            (long_side, short_side, json_id_string(m.get("id")))
        {
            let ids_ok = match (json_id_string(ls.get("id")), json_id_string(ss.get("id"))) {
                (Some(lid), Some(sid)) => lid != sid,
                (None, _) | (Some(_), None) => false,
            };
            let market_ids_ok = match (
                json_id_string(ls.get("marketId")),
                json_id_string(ss.get("marketId")),
            ) {
                (Some(lmid), Some(smid)) => lmid == parent_id && smid == parent_id,
                (None, _) | (Some(_), None) => false,
            };
            let ident_ok = [ls, ss].into_iter().all(|s| match s.get("identifier") {
                None | Some(Value::Null) => true,
                Some(Value::String(ident)) => ident == slug,
                Some(Value::Bool(_) | Value::Number(_) | Value::Array(_) | Value::Object(_)) => {
                    false
                }
            });
            let descs = (
                ls.get("description")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty()),
                ss.get("description")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty()),
            );
            if ids_ok && market_ids_ok && ident_ok {
                if let ((Some(long_desc), Some(short_desc)), Some(lp_raw), Some(sp_raw)) = (
                    descs,
                    ls.get("price").filter(|v| !v.is_null()),
                    ss.get("price").filter(|v| !v.is_null()),
                ) {
                    let yes_px = parse_q_value(ORIGIN, channel, "marketSides.long.price", lp_raw)?;
                    let no_px = parse_q_value(ORIGIN, channel, "marketSides.short.price", sp_raw)?;
                    if !yes_px.is_negative()
                        && !no_px.is_negative()
                        && yes_px.add(&no_px) == Q::one()
                    {
                        let label = if yes_px == Q::one() {
                            long_desc.to_owned()
                        } else if no_px == Q::one() {
                            short_desc.to_owned()
                        } else {
                            format!("{long_desc} / {short_desc}")
                        };
                        events.push(Event::Determination {
                            listing: listing(slug),
                            value: yes_px,
                            unit: usd_per_contract(),
                            basis: None,
                            label,
                            preliminary: false,
                            stated_underlying: settlement_underlying,
                        });
                    }
                }
            }
        }
    }
    // Closure withdraws executable depth even when side identity or
    // settlement amounts have yet to be published.
    let status = m.get("status").and_then(Value::as_str);
    if matches!(
        status,
        Some("MARKET_STATUS_CLOSED" | "MARKET_STATUS_RESOLVED")
    ) || m.get("closed").and_then(Value::as_bool) == Some(true)
    {
        events.push(Event::LifecycleSignal {
            origin: ORIGIN.to_owned(),
            target: listing(slug),
            kind: LifecycleKind::Closed,
            detail: match status {
                Some(value) => value.to_owned(),
                None => "closed".to_owned(),
            },
            effective_at: None,
        });
    }
    Ok(())
}

fn decode_events_or_markets(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let mut recognized = false;
    if let Some(ev_list) = val.get("events").and_then(Value::as_array) {
        recognized = true;
        for ev in ev_list {
            if let Some(markets) = ev.get("markets").and_then(Value::as_array) {
                // An anonymous container makes no event membership assertion.
                // Its independently named declarations still change the book.
                let id = match ev.get("id") {
                    None | Some(Value::Null) => None,
                    Some(raw) => Some(json_id_string(Some(raw)).filter(|s| !s.trim().is_empty())
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid event id"))?),
                };
                for m in markets {
                    push_pmus_market(channel, &mut events, m, id.as_deref())?;
                }
            }
        }
    }
    if let Some(markets) = val.get("markets").and_then(Value::as_array) {
        recognized = true;
        for m in markets {
            push_pmus_market(channel, &mut events, m, None)?;
        }
    }
    if let Some(single) = val.get("market") {
        recognized = true;
        push_pmus_market(channel, &mut events, single, None)?;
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

fn push_book_state(events: &mut Vec<Event>, md: &Value, slug: &str) {
    if let Some(state_s) = md.get("state").and_then(Value::as_str) {
        let lifecycle = match state_s {
            "MARKET_STATE_SUSPENDED"
            | "MARKET_STATE_HALTED"
            | "INSTRUMENT_STATE_SUSPENDED"
            | "INSTRUMENT_STATE_HALTED"
            | "INSTRUMENT_STATE_CLOSED"
            | "INSTRUMENT_STATE_PENDING"
            | "INSTRUMENT_STATE_PREOPEN"
            | "INSTRUMENT_STATE_MATCH_AND_CLOSE_AUCTION" => Some(LifecycleKind::Halted),
            "MARKET_STATE_EXPIRED"
            | "MARKET_STATE_TERMINATED"
            | "INSTRUMENT_STATE_EXPIRED"
            | "INSTRUMENT_STATE_TERMINATED" => Some(LifecycleKind::Closed),
            "INSTRUMENT_STATE_OPEN" | "MARKET_STATE_OPEN" => Some(LifecycleKind::Activated),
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
    push_book_state(&mut events, md, slug);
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
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing id"))?;
        let slug = o
            .get("marketSlug")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order missing marketSlug"))?;
        let order_intent = match o.get("intent").and_then(Value::as_str) {
            Some("ORDER_INTENT_BUY_LONG") => OrderIntent::BuyLong,
            Some("ORDER_INTENT_SELL_LONG") => OrderIntent::SellLong,
            Some("ORDER_INTENT_BUY_SHORT") => OrderIntent::BuyShort,
            Some("ORDER_INTENT_SELL_SHORT") => OrderIntent::SellShort,
            Some(other) => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected PMUS order intent {other:?}"),
                ))
            }
            None => match o.get("side").and_then(Value::as_str) {
                Some("ORDER_SIDE_BUY") => OrderIntent::BuyLong,
                Some("ORDER_SIDE_SELL") => OrderIntent::SellLong,
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected PMUS order side {other:?}"),
                    ))
                }
            },
        };
        let side = order_intent.yes_side();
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
            intent: order_intent,
            limit,
            qty,
            filled,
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

/// Public-only market socket. Even a marketData envelope can carry a
/// currency declaration and a halt. Never classify by body prefix alone.
pub fn public_market(origin:&str,channel:&str,account:&str,kind:u16)->bool {
    origin==ORIGIN && channel=="ws/markets" && account.is_empty() && kind==1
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
        push_book_state(&mut events, md, slug);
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
        push_book_state(&mut events, mdl, slug);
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
                ))
            }
        };
        let event_ts = tr
            .get("executedTime")
            .or_else(|| tr.get("tradeTime"))
            .or_else(|| tr.get("timestamp"))
            .or_else(|| tr.get("transactTime"))
            .and_then(Value::as_str)
            .and_then(|s| parse_rfc3339(ORIGIN, s));
        return Ok(vec![Event::TradePrint {
            origin: ORIGIN.to_owned(),
            listing: listing(slug),
            side,
            price,
            qty,
            trade_id,
            event_ts,
            sending_ts: None,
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

fn decode_ws_private(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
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
                        let order_intent = match ord.get("intent").and_then(Value::as_str) {
                            Some("ORDER_INTENT_BUY_LONG") => OrderIntent::BuyLong,
                            Some("ORDER_INTENT_SELL_LONG") => OrderIntent::SellLong,
                            Some("ORDER_INTENT_BUY_SHORT") => OrderIntent::BuyShort,
                            Some("ORDER_INTENT_SELL_SHORT") => OrderIntent::SellShort,
                            other => {
                                return Err(DecodeError::new(
                                    ORIGIN,
                                    channel,
                                    format!("unexpected PMUS execution order intent {other:?}"),
                                ))
                            }
                        };
                        let side = order_intent.yes_side();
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
                            intent: order_intent,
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
    // A balance snapshot or change is read by its declaration, the same message the REST balances
    // page is (rows/sources/polymarket-us.json, "polymarket-us.balances").
    // A balance change is an attestation of the balance after it; the posting it describes reaches
    // the account from /v1/portfolio/activities, the one posting stream.
    if val.get("accountBalancesSnapshot").is_some() || val.get("accountBalancesUpdate").is_some() {
        let message = crate::message::Message::named("polymarket-us.balances").ok_or_else(|| {
            DecodeError::new(ORIGIN, channel, "polymarket-us.balances is not declared")
        })?;
        let frame = crate::message::Frame { origin: ORIGIN, channel, account, stream_id };
        return crate::message::read(message, frame, payload).map(|stated| stated.events);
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
                    ))
                }
            };
            let event_ts = rt
                .get("executedTime")
                .or_else(|| rt.get("tradeTime"))
                .or_else(|| rt.get("timestamp"))
                .or_else(|| rt.get("transactTime"))
                .and_then(Value::as_str)
                .and_then(|s| parse_rfc3339(ORIGIN, s));
            return Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(slug),
                side,
                price,
                qty,
                trade_id,
                event_ts,
                sending_ts: None,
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
                return Ok(vec![rfq_signal(channel, obj, action)?]);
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

/// One RFQ as Polymarket US states it, in an RFQ event (`rfqEvent.<event>.rfq`, or the quote it
/// carries) or in a page of `GET /v1/rfqs` (`v1RFQ`): its id, instrument, size, cash notional,
/// combination legs and times, under the action the event or the RFQ's status states.
fn rfq_signal(channel: &str, obj: &Value, action: RfqAction) -> Result<Event, DecodeError> {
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
    let target_cost = match inner
        .get("cashOrderQty")
        .or_else(|| inner.get("cashOrderQtyDecimal"))
        .filter(|v| !v.is_null())
    {
        Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.cashOrderQty", v)?),
        None => None,
    };
    let mut legs = Vec::new();
    if let Some(arr) = inner.get("comboLegs").and_then(Value::as_array) {
        for leg in arr {
            let Some(sym) = leg
                .get("symbol")
                .or_else(|| leg.get("marketSlug"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            else {
                continue;
            };
            let leg_side = match leg.get("side").and_then(Value::as_str) {
                Some("SIDE_BUY" | "ORDER_SIDE_BUY" | "BUY") => Some(Side::Buy),
                Some("SIDE_SELL" | "ORDER_SIDE_SELL" | "SELL") => Some(Side::Sell),
                None | Some("" | "SIDE_UNSPECIFIED" | "ORDER_SIDE_UNSPECIFIED") => None,
                Some(other) => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected PMUS comboLeg side {other:?}"),
                    ))
                }
            };
            legs.push(RfqLegSelection {
                event_id: None,
                market_id: sym.to_owned(),
                listing: Some(listing(sym)),
                side: leg_side,
                yes_settlement_value: None,
            });
        }
    }
    let native_ts = inner
        .get("updatedTime")
        .or_else(|| inner.get("createdTime"))
        .and_then(Value::as_str)
        .and_then(|s| parse_rfc3339(ORIGIN, s));
    let quote_id = inner
        .get("quoteId")
        .or_else(|| obj.get("quoteId"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .map(ToOwned::to_owned);
    let has_details = quote_id.is_some()
        || target_cost.is_some()
        || !legs.is_empty()
        || native_ts.is_some();
    let details = if has_details {
        Some(Box::new(RfqDetails {
            quote_id,
            legs,
            target_cost,
            native_ts,
            ..RfqDetails::default()
        }))
    } else {
        None
    };
    Ok(Event::RfqSignal {
        origin: ORIGIN.to_owned(),
        listing: listing(slug),
        rfq_id,
        action,
        side: None,
        qty,
        price,
        details,
    })
}

/// A page of Polymarket US's list of RFQs (`GET /v1/rfqs`, `v1GetRFQsResponse`): each RFQ under
/// the action its status states, RFQ_STATUS_OPEN as open and RFQ_STATUS_CLOSED as closed.
fn decode_rfqs(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let rfqs = val
        .get("rfqs")
        .and_then(Value::as_array)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing rfqs array"))?;
    let mut events = Vec::with_capacity(rfqs.len());
    for rfq in rfqs {
        let action = match rfq.get("status").and_then(Value::as_str) {
            Some("RFQ_STATUS_OPEN") => RfqAction::Created,
            Some("RFQ_STATUS_CLOSED") => RfqAction::Deleted,
            other => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected PMUS RFQ status {other:?}"),
                ))
            }
        };
        events.push(rfq_signal(channel, rfq, action)?);
    }
    Ok(events)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A page of GET /v1/rfqs (pmus_rfqs_openapi, v1GetRFQsResponse): each RFQ under the action
    /// its status states, with its combination's legs.
    #[test]
    fn a_page_of_rfqs_states_each_open_rfq_with_its_legs_and_each_closed_one_closed() {
        let page = br#"{"rfqs":[
            {"id":"rfq_1","symbol":"caoc-combo-1","qtyDecimal":"10","status":"RFQ_STATUS_OPEN",
             "createdTime":"2026-12-14T03:00:00Z","restRemainder":false,
             "comboLegs":[{"symbol":"nfl-a","side":"SIDE_BUY"},{"symbol":"nfl-b","side":"SIDE_SELL"}]},
            {"id":"rfq_2","symbol":"nfl-c","cashOrderQty":"25","status":"RFQ_STATUS_CLOSED"}
        ],"cursor":""}"#;
        let events = read(Reader::Rfqs, "rest/rfqs", "acct", 1, page).expect("page");
        let [Event::RfqSignal { rfq_id, action, qty, details: Some(details), .. }, Event::RfqSignal { rfq_id: closed, action: closed_action, .. }] =
            events.as_slice()
        else {
            panic!("two RFQ signals");
        };
        assert_eq!(rfq_id, "rfq_1");
        assert!(matches!(action, RfqAction::Created));
        assert!(qty.as_ref() == Some(&Q::from_u64(10)));
        assert_eq!(details.legs.len(), 2);
        assert!(matches!(details.legs[0].side, Some(Side::Buy)) && matches!(details.legs[1].side, Some(Side::Sell)));
        assert_eq!(closed, "rfq_2");
        assert!(matches!(closed_action, RfqAction::Deleted));
        // A status the list does not define is refused, never read as open.
        let odd = br#"{"rfqs":[{"id":"rfq_3","symbol":"x","status":"RFQ_STATUS_PAUSED"}]}"#;
        assert!(read(Reader::Rfqs, "rest/rfqs", "acct", 1, odd).is_err());
    }
    use exact::num::{PosMag, Sign};

    /// Read a standalone payload as the checked-in declarations bind its channel.
    fn decode(channel: &str, account: &str, stream_id: u64, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
        crate::declared_frame(ORIGIN, channel, account, stream_id, payload)
    }

    #[test]
    fn nested_public_membership_is_not_settlement_authority() {
        let bytes = br#"{"events":[{"id":"6442","markets":[{"slug":"tec-mls-winner-2026-11-07-vwh"},{"slug":"tec-mls-winner-2026-11-07-ner"}]}]}"#;
        let events = decode("rest/events", "", 1, bytes).expect("nested markets");
        assert_eq!(events.len(), 2);
        for event in events {
            let Event::ListingDeclared { params, .. } = event else { panic!("listing") };
            assert!(params.iter().any(|p| matches!(&p.value, ParamValue::Quantity { quantity }
                if quantity.id().registry() == b"polymarket-us event" && quantity.id().code() == b"6442")));
            assert!(!params.iter().any(|p| matches!(p.value, ParamValue::Agreement { .. })));
        }
        let anonymous = br#"{"events":[{"markets":[{"slug":"sample"}]}]}"#;
        let direct = br#"{"markets":[{"slug":"sample"}]}"#;
        assert!(decode("rest/events", "", 1, anonymous).unwrap()
            == decode("rest/markets", "", 1, direct).unwrap());
        for id in ["false", "[]", "{}", "-1", r#"" ""#] {
            let invalid = format!(r#"{{"events":[{{"id":{id},"markets":[{{"slug":"sample"}}]}}]}}"#);
            assert!(decode("rest/events", "", 1, invalid.as_bytes()).is_err());
        }
    }

    fn ratio(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).expect("nonzero"))
    }

    #[test]
    fn push_pmus_market_preserves_asset_price_terms_separates_settlement_and_refuses_positional_inversion(
    ) {
        // Control 1 (`macondo` #100/#103 real inversion shape): outcomes=["No","Yes"],
        // outcomePrices=["1","0"], while named marketSides has long=true Yes price="1"!
        let inverted_resolved = br#"{"markets":[{
            "id":"3180461",
            "slug":"cpc-btc-above-hr-2026-10-13-0400z-77400",
            "closed":true,
            "status":"MARKET_STATUS_RESOLVED",
            "outcomes":"[\"No\",\"Yes\"]",
            "outcomePrices":"[\"1\",\"0\"]",
            "marketSides":[
                {"id":"2812810","marketId":3180461,"identifier":"cpc-btc-above-hr-2026-10-13-0400z-77400","description":"Yes","price":"1","long":true},
                {"id":"2812811","marketId":3180461,"identifier":"cpc-btc-above-hr-2026-10-13-0400z-77400","description":"No","price":"0","long":false}
            ],
            "assetPriceTerms":{
                "marketType":"ASSET_PRICE_MARKET_TYPE_ABOVE",
                "asset":{"assetClass":"ASSET_CLASS_CRYPTO","symbol":"btc"},
                "indexSymbol":"BRTI",
                "horizon":"1h",
                "windowStart":"2026-10-13T03:00:00Z",
                "windowEnd":"2026-10-13T04:00:00Z",
                "priceToBeat":null,
                "strike":{"value":"77400","currency":"USD"},
                "settlementPrice":{"value":"83217.47","currency":"USD"},
                "priceDecimals":2
            }
        }]}"#;
        let evs = decode("rest/markets", "", 1, inverted_resolved).expect("decode resolved");
        assert_eq!(
            evs.len(),
            3,
            "declaration, determination and closure"
        );
        let Event::ListingDeclared { params, .. } = &evs[0] else {
            panic!("expected ListingDeclared first");
        };
        assert!(params.iter().any(|p| p.quantity.id().code() == b"strike"
            && p.value
                == ParamValue::Scalar {
                    value: Q::from_u64(77_400)
                }));
        assert!(params
            .iter()
            .any(|p| p.quantity.id().code() == b"price_decimals"
                && p.value
                    == ParamValue::Scalar {
                        value: Q::from_u64(2)
                    }));
        assert!(params
            .iter()
            .any(|p| p.quantity.id().code() == b"window_start"));
        assert!(params
            .iter()
            .any(|p| p.quantity.id().code() == b"window_end"));
        // Null `priceToBeat` MUST stay absent (never coerced to 0), and `settlementPrice` MUST
        // NEVER enter declaration params!
        assert!(!params
            .iter()
            .any(|p| p.quantity.id().code() == b"price_to_beat"));
        assert!(!params
            .iter()
            .any(|p| p.quantity.id().code() == b"settlement_price"));

        // Final Determination MUST follow named `marketSides[long=true]`, NOT positional outcomes!
        let Event::Determination {
            value,
            label,
            preliminary,
            stated_underlying,
            ..
        } = &evs[1]
        else {
            panic!("expected Determination second");
        };
        assert!(
            *value == Q::one(),
            "named long=true Yes=1 must NOT invert to 0"
        );
        assert_eq!(label, "Yes");
        assert!(!preliminary);
        let sv = stated_underlying
            .as_ref()
            .expect("settlementPrice preserved on Determination");
        assert_eq!(sv.text, "83217.47 USD");
        assert!(sv.value == Some(ratio(8_321_747, 100)));

        // Control 2 (`libertas` #136 XRP d20261207_p0017 row 118 shape): `priceToBeat=null`,
        // `settlementPrice={"value":"0.77430","currency":"USD"}` -> denomination MUST be preserved
        // on `Determination.stated_underlying` AND MUST NOT leak into `ListingDeclared`!
        let xrp_no_opening = br#"{"markets":[{
            "id":"9100001",
            "slug":"cpcxrp-xrp-updown-15m-2026-12-07-0015z",
            "closed":true,
            "status":"MARKET_STATUS_RESOLVED",
            "marketSides":[
                {"id":"91000011","marketId":9100001,"identifier":"cpcxrp-xrp-updown-15m-2026-12-07-0015z","description":"Up","price":"0","long":true},
                {"id":"91000012","marketId":9100001,"identifier":"cpcxrp-xrp-updown-15m-2026-12-07-0015z","description":"Down","price":"1","long":false}
            ],
            "assetPriceTerms":{
                "marketType":"ASSET_PRICE_MARKET_TYPE_UP_DOWN",
                "indexSymbol":"XRPUSD_RTI",
                "horizon":"15m",
                "priceToBeat":null,
                "settlementPrice":{"value":"0.77430","currency":"USD"},
                "priceDecimals":5
            }
        }]}"#;
        let evs_xrp = decode("rest/markets", "", 1, xrp_no_opening).expect("decode xrp");
        assert_eq!(evs_xrp.len(), 3);
        let Event::ListingDeclared {
            params: xrp_params, ..
        } = &evs_xrp[0]
        else {
            panic!("expected ListingDeclared");
        };
        assert!(
            !xrp_params
                .iter()
                .any(|p| p.quantity.id().code() == b"asset_price_currency"),
            "settlementPrice currency MUST NOT leak into declaration params when no opening amount exists"
        );
        let Event::Determination {
            value: xrp_val,
            label: xrp_lbl,
            stated_underlying: xrp_sv,
            ..
        } = &evs_xrp[1]
        else {
            panic!("expected Determination");
        };
        assert!(*xrp_val == Q::zero());
        assert_eq!(xrp_lbl, "Down");
        let xrp_sv = xrp_sv.as_ref().expect("stated underlying");
        assert_eq!(xrp_sv.text, "0.77430 USD");
        assert!(xrp_sv.value == Some(ratio(77_430, 100_000)));

        // Control 3: closed market WITHOUT MARKET_STATUS_RESOLVED MUST NOT assert finality!
        let closed_unresolved = br#"{"markets":[{
            "id":"500",
            "slug":"cpcxrp-xrp-updown-15m-2026-12-07-0015z",
            "closed":true,
            "status":"MARKET_STATUS_CLOSED",
            "marketSides":[
                {"id":"1","marketId":500,"description":"Up","price":"0.51","long":true},
                {"id":"2","marketId":500,"description":"Down","price":"0.49","long":false}
            ],
            "assetPriceTerms":{
                "marketType":"ASSET_PRICE_MARKET_TYPE_UP_DOWN",
                "indexSymbol":"XRPUSD_RTI",
                "horizon":"15m",
                "priceToBeat":null,
                "priceDecimals":5
            }
        }]}"#;
        let evs2 = decode("rest/markets", "", 1, closed_unresolved).expect("decode unresolved");
        assert_eq!(
            evs2.len(),
            2,
            "closed-but-unresolved market must emit zero Determination"
        );
        assert!(matches!(evs2[0], Event::ListingDeclared { .. }));

        // Control 4 (`libertas` #136 adversarial identity defects): foreign marketId, missing side
        // id, extra side missing `long`, missing side `description`, and positional-only payload
        // MUST ALL refuse to emit `Event::Determination`!
        let adversarial_cases: &[(&str, &[u8])] = &[
            (
                "foreign_market_id",
                br#"{"markets":[{"id":"3180461","slug":"s-foreign","closed":true,"status":"MARKET_STATUS_RESOLVED","marketSides":[{"id":"1","marketId":9999999,"description":"Yes","price":"1","long":true},{"id":"2","marketId":3180461,"description":"No","price":"0","long":false}]}]}"#,
            ),
            (
                "missing_side_id",
                br#"{"markets":[{"id":"3180461","slug":"s-noid","closed":true,"status":"MARKET_STATUS_RESOLVED","marketSides":[{"marketId":3180461,"description":"Yes","price":"1","long":true},{"id":"2","marketId":3180461,"description":"No","price":"0","long":false}]}]}"#,
            ),
            (
                "extra_side_missing_long",
                br#"{"markets":[{"id":"3180461","slug":"s-extra","closed":true,"status":"MARKET_STATUS_RESOLVED","marketSides":[{"id":"1","marketId":3180461,"description":"Yes","price":"1","long":true},{"id":"2","marketId":3180461,"description":"No","price":"0","long":false},{"id":"3","marketId":3180461,"description":"Void","price":"0"}]}]}"#,
            ),
            (
                "missing_description_no_synthesis",
                br#"{"markets":[{"id":"3180461","slug":"s-nodesc","closed":true,"status":"MARKET_STATUS_RESOLVED","marketSides":[{"id":"1","marketId":3180461,"description":"","price":"1","long":true},{"id":"2","marketId":3180461,"description":"No","price":"0","long":false}]}]}"#,
            ),
            (
                "positional_only",
                br#"{"markets":[{"id":"3180461","slug":"s-pos","closed":true,"status":"MARKET_STATUS_RESOLVED","outcomes":"[\"No\",\"Yes\"]","outcomePrices":"[\"1\",\"0\"]"}]}"#,
            ),
        ];
        for (name, payload) in adversarial_cases {
            let evs_adv = decode("rest/markets", "", 1, payload).expect("decode adv");
            assert_eq!(
                evs_adv.len(),
                2,
                "adversarial case `{name}` MUST refuse named Determination"
            );
            assert!(matches!(evs_adv[0], Event::ListingDeclared { .. }));
            assert!(matches!(evs_adv[1], Event::LifecycleSignal { kind: LifecycleKind::Closed, .. }));
        }
    }

    #[test]
    fn decodes_real_pmus_rfq_created_fixture_with_13_combo_legs_and_cash_order_qty() {
        let fixture_raw =
            include_bytes!("../../../rows/evidence/fixtures/polymarket-us/rfq_created.json");
        let wrap: Value = serde_json::from_slice(fixture_raw).expect("valid fixture json");
        let payload = serde_json::to_vec(wrap.get("payload").expect("payload")).expect("bytes");
        let evs = decode("ws/private", "acct", 1, &payload).expect("decode rfq_created");
        assert_eq!(evs.len(), 1);
        let Event::RfqSignal {
            rfq_id,
            action,
            qty,
            price,
            details,
            ..
        } = &evs[0]
        else {
            panic!("expected RfqSignal");
        };
        assert_eq!(rfq_id, "c3328b96-0ccc-4a54-b47b-1ca7dc427891");
        assert_eq!(*action, RfqAction::Created);
        assert!(qty.is_none());
        assert!(
            price.is_none(),
            "cashOrderQty must NOT be conflated with unit price"
        );
        let det = details.as_ref().expect("RfqDetails present");
        assert!(det.target_cost == Some(Q::from_u64(10)));
        assert!(det.native_ts.is_some());
        assert_eq!(det.legs.len(), 13);
        assert_eq!(
            det.legs[0].market_id,
            "astatc-nba-lac-min-2026-12-06-pts-ayodos-gte10"
        );
        assert!(matches!(det.legs[0].side, Some(Side::Buy)));
        let leg_ag = det.legs[0]
            .listing
            .as_ref()
            .expect("scoped child Agreement present");
        assert_eq!(leg_ag.id().registry(), b"polymarket-us market");
        assert_eq!(
            leg_ag.id().code(),
            b"astatc-nba-lac-min-2026-12-06-pts-ayodos-gte10"
        );
    }
}
