//! Typed Kalshi REST v2 & WebSocket v2 decoders emitting canonical [`view::Event`]s.
//!
//! Exact clearing rules realized directly from Kalshi's OpenAPI/AsyncAPI specs and rulebook:
//! - Every fill on `outcome_side == "yes"` debits `-(count * yes_price)` and on `"no"` debits
//!   `-(count * no_price)`, plus `-fee_cost`.
//! - Settlements post their reported revenue; collateral offsets bind to the original fills.
//!   ($1 per matched YES+NO pair), plus constitutive `Event::Determination` when `value_dollars` is
//!   stated.
//! - Applied deposits post `amount_cents / 100`.
//! - Complete `market -> event -> series -> PDF` provenance chain via `Event::AgreementTerms`.
//! - WS `orderbook_snapshot`/`orderbook_delta` carry exact `(stream_id, seq)`; `ticker` populates
//!   orthogonal `BookExtent::Top` quotes without touching full L2 books; `market_lifecycle_v2`,
//!   `event_lifecycle`, `milestone_updated`, and `cfbenchmarks_value` decode cleanly into typed
//!   domain events.

use exact::name::{Agreement, Party, Quantity, Scoped, Source};
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::{Event, LevelOp, LevelUpdate, LifecycleKind, RfqAction, StatedValue};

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

fn transfer_inputs(account:&str, record_id:&str, posting_id:String, amount:Q,
    direction:Q, effective_at:Option<exact::instant::UtcInstant>) -> Event {
    Event::AccountEvidence {
        origin:ORIGIN.to_owned(),account:account.to_owned(),asset:usd_asset(),
        fact:view::AccountFact::PostingInputs { posting:view::PostingInputs {
            occurrence_id:crate::accounting::identity(&[ORIGIN,account,"cash-transfer",record_id,&posting_id]),
            record_id:record_id.to_owned(),posting_id,kind:"cash_transfer".to_owned(),
            listing:Agreement::of(Scoped::of(b"kalshi account",account.as_bytes())),
            inputs:vec![("transaction_amount".to_owned(),amount),("cash_direction".to_owned(),direction)],
            effective_at,order_id:None,
        } },
    }
}

fn transfer_fee_inputs(account: &str, record_id: &str, posting_id: String, assessed_fee: Q,
    effective_at: Option<exact::instant::UtcInstant>) -> Event {
    Event::AccountEvidence {
        origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
        fact: view::AccountFact::PostingInputs { posting: view::PostingInputs {
            occurrence_id: crate::accounting::identity(&[ORIGIN, account, "transfer-fee-assessment", record_id, &posting_id]),
            record_id: record_id.to_owned(), posting_id, kind: "transfer_fee_assessment".to_owned(),
            listing: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
            inputs: vec![("assessed_fee".to_owned(), assessed_fee)], effective_at, order_id: None,
        } },
    }
}

fn balance_component(channel: &str, account: &str, subaccount: Option<u64>, exchange_index: u64,
    amount: Q, entry: &Value) -> Result<Event, DecodeError> {
    let scope = match subaccount {
        Some(number) => format!("{account}/subaccount/{number}/exchange/{exchange_index}"),
        None => format!("{account}/exchange/{exchange_index}"),
    };
    let native = serde_json::to_string(entry).map_err(|_| DecodeError::new(ORIGIN, channel, "cannot retain native balance component"))?;
    let mut context = vec![term_param(b"exchange_index", ParamValue::Scalar { value: Q::from_u64(exchange_index) })];
    if let Some(number) = subaccount { context.push(term_param(b"subaccount_number", ParamValue::Scalar { value: Q::from_u64(number) })); }
    Ok(Event::AccountEvidence { origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
        fact: view::AccountFact::BalanceComponent { component: Box::new(view::BalanceComponent {
            occurrence_id: crate::accounting::identity(&[ORIGIN, account, channel, &scope, &native]),
            record_id: scope.clone(), component: Agreement::of(Scoped::of(b"kalshi balance component", scope.as_bytes())),
            subaccount: subaccount.map(|number| Agreement::of(Scoped::of(b"kalshi subaccount", format!("{account}/{number}").as_bytes()))),
            exchange: Agreement::of(Scoped::of(b"kalshi exchange", exchange_index.to_string().as_bytes())),
            amount, updated_at: entry.get("updated_ts").and_then(Value::as_i64).map(|at| unix_secs_instant(ORIGIN, at)), context,
        }) },
    })
}

fn account_value(channel: &str, account: &str, subject: Agreement, measure: &str, value: Q,
    updated_at: Option<exact::instant::UtcInstant>, native: &Value) -> Result<Event, DecodeError> {
    let raw = serde_json::to_vec(native).map_err(|_| DecodeError::new(ORIGIN, channel, "cannot retain native account value"))?;
    let digest = String::from_utf8(view::source::sha256_digest(&raw).lower_hex()).expect("hex is UTF-8");
    let record_id = format!("{channel}/{measure}/{digest}");
    Ok(Event::AccountEvidence { origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
        fact: view::AccountFact::ValueAttestation { value: Box::new(view::AccountValue {
            occurrence_id: crate::accounting::identity(&[ORIGIN, account, "account-value", &record_id]),
            record_id, subject, measure: Quantity::of(Scoped::of(b"kalshi field", measure.as_bytes())),
            value, unit: usd_unit(), updated_at,
        }) },
    })
}

/// Decode one Kalshi REST or WebSocket (JSON or Predictions SBE v1 binary) payload by exact
/// channel name.
pub fn decode(
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    if channel == "ws/v2" && !payload.is_empty() && payload[0] != b'{' {
        return crate::kalshi_sbe::decode_sbe(channel, account, stream_id, payload);
    }
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    let mut events = match channel {
        "issuer/gmail" => crate::issuer::kalshi_receipt(account, &val, payload),
        "rest/balance" => decode_balance(channel, account, &val),
        "rest/fills" | "rest/historical_fills" => decode_fills(channel, account, &val, payload),
        "rest/settlements" => decode_settlements(channel, account, &val),
        "rest/deposits" => decode_deposits(channel, account, &val),
        "rest/withdrawals" => decode_withdrawals(channel, account, &val),
        "rest/credit_history" => decode_credit_history(channel, account, &val),
        "rest/orders" | "rest/order" | "rest/historical_orders" | "rest/orders/batched" => {
            decode_orders(channel, account, &val, payload)
        }
        "rest/positions" | "rest/historical_positions" => decode_positions(channel, account, &val),
        "rest/historical_cutoff" => decode_historical_cutoff(channel, &val),
        "rest/incentives" => decode_incentives(channel, &val),
        "rest/rfqs" => decode_rfqs(channel, &val),
        "rest/subaccount_balances" => decode_subaccount_balances(channel, account, &val),
        "rest/subaccount_transfers" => decode_subaccount_transfers(channel, account, &val),
        "rest/account_limits" => decode_account_limits(channel, account, &val),
        "rest/order_groups" => decode_order_groups(channel, &val),
        "rest/markets"
        | "rest/historical_markets"
        | "rest/events"
        | "rest/events_open"
        | "rest/events_unopened"
        | "rest/events_closed"
        | "rest/events_settled"
        | "rest/event"
        | "rest/multivariate_events" => decode_markets_or_events(channel, &val),
        "rest/series" => decode_series(channel, account, &val, payload),
        "rest/series_fee_changes" => decode_series_fee_changes(channel, account, &val, payload),
        "ws/v2" => decode_ws(channel, account, stream_id, &val),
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
    }?;
    // Event/market overrides are current native observations. Neither their response time
    // nor an unrelated metadata update is an issuer fee-effective timestamp.
    let observed: Vec<_> = events.iter().filter_map(|event| {
        let native = if let Event::AgreementTerms { agreement, params } = event {
            (agreement.id().registry() == b"kalshi event").then_some((agreement, params))
        } else if let Event::ListingDeclared { listing, params, .. } = event {
            (listing.id().registry() == b"kalshi market").then_some((listing, params))
        } else { None };
        let (agreement, params) = native?;
        let params: Vec<_> = params.iter().filter(|parameter|
            matches!(parameter.quantity.id().code(), b"fee_type" | b"fee_multiplier")).cloned().collect();
        if params.is_empty() { None } else { Some((agreement.clone(), params)) }
    }).collect();
    if !observed.is_empty() {
        let document = crate::accounting::native_document(ORIGIN, channel, account, payload);
        for (agreement, params) in observed {
            events.push(Event::AgreementTermsObservation { agreement,
                observation: Box::new(view::AgreementTermsObservation { params, source: document.version().clone() }) });
        }
        events.push(document.into_event());
    }
    Ok(events)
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
    let portfolio = match val.get("portfolio_value_dollars").filter(|value| !value.is_null()) {
        Some(value) => Some(parse_q_value(ORIGIN, channel, "portfolio_value_dollars", value)?),
        None => val.get("portfolio_value").and_then(Value::as_i64).map(cents_to_q),
    };
    if let Some(value) = portfolio {
        events.push(account_value(channel, account,
            Agreement::of(Scoped::of(b"kalshi balance response", account.as_bytes())), "portfolio_value", value,
            val.get("updated_ts").and_then(Value::as_i64).map(|at| unix_secs_instant(ORIGIN, at)), val)?);
    }
    if let Some(breakdown) = val.get("balance_breakdown").and_then(Value::as_array) {
        for entry in breakdown {
            if let (Some(idx), Some(b_val)) = (
                entry.get("exchange_index").and_then(Value::as_u64),
                entry.get("balance").filter(|v| !v.is_null()),
            ) {
                let shard_bal = parse_q_value(ORIGIN, channel, "balance_breakdown.balance", b_val)?;
                events.push(balance_component(channel, account, None, idx, shard_bal, entry)?);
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
        if fee_cents < 0 { return Err(DecodeError::new(ORIGIN, channel, "deposit fee assessment is negative")); }
        let effective_at = dep
            .get("finalized_ts")
            .and_then(Value::as_i64)
            .map(|ts| unix_secs_instant("kalshi", ts));
        events.push(transfer_inputs(account,id,format!("dep:{id}"),cents_to_q(cents),
            Q::one(),effective_at.clone()));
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
            events.push(transfer_fee_inputs(account, id, format!("dep_fee:{id}"), cents_to_q(fee_cents), effective_at.clone()));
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
        if fee_cents < 0 { return Err(DecodeError::new(ORIGIN, channel, "withdrawal fee assessment is negative")); }
        let effective_at = wd
            .get("finalized_ts")
            .and_then(Value::as_i64)
            .or_else(|| wd.get("created_ts").and_then(Value::as_i64))
            .map(|ts| unix_secs_instant("kalshi", ts));
        events.push(transfer_inputs(account,id,format!("wd:{id}"),cents_to_q(amount_cents),
            Q::one().neg(),effective_at.clone()));
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("wd:{id}"),
            amount: cents_to_q(amount_cents).neg(),
            kind: "withdrawal".to_owned(),
            effective_at:effective_at.clone(),
        });
        if fee_cents != 0 {
            events.push(transfer_fee_inputs(account, id, format!("wd_fee:{id}"), cents_to_q(fee_cents),
                wd.get("finalized_ts").and_then(Value::as_i64).map(|ts| unix_secs_instant(ORIGIN, ts))));
            events.push(Event::CashPosting {
                origin:ORIGIN.to_owned(),account:account.to_owned(),asset:usd_asset(),
                posting_id:format!("wd_fee:{id}"),amount:cents_to_q(fee_cents).neg(),
                kind:"withdrawal_fee".to_owned(),effective_at,
            });
        }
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
        events.push(transfer_inputs(account,id,format!("credit:{id}"),amount.clone(),
            Q::one(),effective_at.clone()));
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

/// A private message's native subaccount is shared by cash, fills, orders and positions.
pub(crate) fn subaccount_identity(
    channel: &str,
    account: &str,
    subaccount: Option<i64>,
) -> Result<String, DecodeError> {
    match subaccount {
        Some(n) if n < 0 => Err(DecodeError::new(ORIGIN, channel, "negative subaccount")),
        Some(n) if n > 0 => Ok(format!("{account}:sub:{n}")),
        Some(_) | None => Ok(account.to_owned()),
    }
}

fn json_subaccount(channel: &str, account: &str, value: &Value) -> Result<String, DecodeError> {
    let number = value
        .get("subaccount")
        .or_else(|| value.get("subaccount_number"));
    let parsed = match number {
        None | Some(Value::Null) => None,
        Some(v) => Some(
            v.as_i64()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid subaccount number"))?,
        ),
    };
    subaccount_identity(channel, account, parsed)
}

/// Canonical fill direction is native YES exposure. The same occurrence identity deduplicates
/// REST and private JSON/SBE delivery; price and fee accounting remain separate cash postings.
pub(crate) fn record_fill_positions(events: &mut Vec<Event>) {
    let mut positions = Vec::new();
    for event in events.iter() {
        let Event::Fill {
            origin,
            account,
            listing,
            trade_id,
            order_id,
            qty,
            side,
            ..
        } = event
        else {
            continue;
        };
        let direction = match side {
            Side::Buy => Q::one(),
            Side::Sell => Q::one().neg(),
        };
        let posting_id = format!("position:{trade_id}");
        let effective_at = events.iter().find_map(|event| {
            let Event::CashPosting {
                posting_id,
                effective_at,
                ..
            } = event
            else {
                return None;
            };
            if posting_id == &format!("fill_p:{trade_id}") {
                effective_at.clone()
            } else {
                None
            }
        });
        positions.push(Event::PositionEvidence {
            origin: origin.clone(),
            account: account.clone(),
            fact: view::PositionFact::Posting {
                listing: listing.clone(),
                posting_id: posting_id.clone(),
                quantity: qty.mul(&direction),
            },
        });
        positions.push(Event::PositionEvidence {
            origin: origin.clone(),
            account: account.clone(),
            fact: view::PositionFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[
                        origin, account, "fill", trade_id,
                    ]),
                    record_id: trade_id.clone(),
                    posting_id,
                    kind: "execution_position".to_owned(),
                    listing: listing.clone(),
                    inputs: vec![
                        ("quantity".to_owned(), qty.clone()),
                        ("position_direction".to_owned(), direction),
                    ],
                    effective_at,
                    order_id: Some(order_id.clone()),
                },
            },
        });
    }
    events.extend(positions);
}

fn resolve_kalshi_side(channel: &str, obj: &Value) -> Result<(Side, &'static str), DecodeError> {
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

fn decode_fills(channel: &str, account: &str, val: &Value, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let document = crate::accounting::native_document(ORIGIN, channel, account, payload);
    let Some(fills) = val.get("fills").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing fills array"));
    };
    for f in fills {
        let account = json_subaccount(channel, account, f)?;
        let fill_id = f
            .get("fill_id")
            .and_then(Value::as_str)
            .or_else(|| f.get("trade_id").and_then(Value::as_str))
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "fill missing fill_id"))?;
        if f.get("trade_id").and_then(Value::as_str).is_some_and(|legacy| legacy != fill_id) {
            return Err(DecodeError::new(ORIGIN,channel,"native fill_id disagrees with its legacy trade_id"));
        }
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
            _ => return Err(DecodeError::new(ORIGIN, channel, "fill missing fee_cost")),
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
        events.push(Event::AccountEvidence {
            origin:ORIGIN.to_owned(), account:account.to_owned(), asset:usd_asset(),
            fact:view::AccountFact::PostingInputs { posting:view::PostingInputs {
                occurrence_id:crate::accounting::identity(&[ORIGIN,&account,"execution-principal",fill_id]),
                record_id:fill_id.to_owned(), posting_id:format!("fill_p:{fill_id}"),
                kind:"execution_principal".to_owned(), listing:listing(ticker),
                inputs:vec![("quantity".to_owned(),qty.clone()),("outlay_price".to_owned(),price.clone())],
                effective_at:effective_at.clone(),order_id:Some(order_id.to_owned()),
            } },
        });
        if let (Some(executed_at),Some(is_taker),Some(yes)) = (
            effective_at.as_ref(),f.get("is_taker").and_then(Value::as_bool),f.get("yes_price_dollars"),
        ) {
            let yes_price = parse_q_value(ORIGIN,channel,"yes_price_dollars",yes)?;
            let mut context = Vec::new();
            // The native schema expressly reserves this field for direct users. Membership
            // is bound to this actual fill, not inferred from its fee or its balance amount.
            if f.get("subaccount_number").and_then(Value::as_u64).is_some() {
                context.push(("membership".to_owned(), "direct".to_owned()));
                let agreement = Agreement::of(Scoped::of(b"kalshi account", account.as_bytes()));
                let params = vec![term_param(b"membership", ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"account membership", b"direct")),
                })];
                events.push(Event::AgreementTerms { agreement: agreement.clone(), params: params.clone() });
                events.push(Event::AgreementTermsRevision { agreement,
                    revision: Box::new(view::AgreementTermsRevision {
                        record_id: format!("membership:{fill_id}"), effective_at: executed_at.clone(),
                        params, source: document.version().clone(),
                    }) });
            }
            events.push(Event::AccountEvidence {
                origin:ORIGIN.to_owned(),account:account.to_owned(),asset:usd_asset(),
                fact:view::AccountFact::FeePostingInputs { posting:Box::new(view::FeePostingInputs {
                    occurrence_id:crate::accounting::identity(&[ORIGIN,&account,"execution-fee",fill_id]),
                    record_id:fill_id.to_owned(),posting_id:format!("fill_f:{fill_id}"),
                    order_id:order_id.to_owned(),listing:listing(ticker),
                    role:if is_taker { view::TermRole::Taker } else { view::TermRole::Maker },
                    terms_at:executed_at.clone(),executed_at:executed_at.clone(),cumulative_quantity:None,
                    quantity:qty.clone(),native_price:price.clone(),yes_price,outlay_price:price.clone(),
                    is_buy:true,context,
                }) },
            });
        }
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

fn decode_settlements(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let Some(settlements) = val.get("settlements").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing settlements array",
        ));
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
        let payout = match s.get("value_dollars").filter(|value| !value.is_null()) {
            Some(value) => Some(parse_q_value(ORIGIN,channel,"value_dollars",value)?),
            None => match s.get("value").filter(|value| !value.is_null()) {
                Some(value) => Some(cents_to_q(value.as_i64()
                    .ok_or_else(|| DecodeError::new(ORIGIN,channel,"legacy settlement value is not integer cents"))?)),
                None => None,
            },
        };
        let settlement_record = format!("settlement:{ticker}:{}",s.get("settled_time")
            .and_then(Value::as_str).ok_or_else(|| DecodeError::new(ORIGIN,channel,"settlement missing settled_time"))?);
        if let Some(payout) = &payout {
            events.push(Event::AccountEvidence {
                origin:ORIGIN.to_owned(),account:account.to_owned(),asset:usd_asset(),
                fact:view::AccountFact::PostingInputs { posting:view::PostingInputs {
                    occurrence_id:crate::accounting::identity(&[ORIGIN,account,"settlement-cash",&settlement_record]),
                    record_id:settlement_record.clone(),posting_id:format!("settle:{ticker}"),
                    kind:"settlement_cash".to_owned(),listing:listing(ticker),
                    inputs:vec![("yes_count".to_owned(),yes_cnt.clone()),("no_count".to_owned(),no_cnt.clone()),
                        ("settlement_price".to_owned(),payout.clone())],
                    effective_at:effective_at.clone(),order_id:None,
                } },
            });
        }
        let position_posting = format!("position_settle:{ticker}");
        events.push(Event::PositionEvidence {
            origin:ORIGIN.to_owned(),account:account.to_owned(),
            fact:view::PositionFact::Posting { listing:listing(ticker),posting_id:position_posting.clone(),
                quantity:no_cnt.sub(&yes_cnt) },
        });
        events.push(Event::PositionEvidence {
            origin:ORIGIN.to_owned(),account:account.to_owned(),
            fact:view::PositionFact::PostingInputs { posting:view::PostingInputs {
                occurrence_id:crate::accounting::identity(&[ORIGIN,account,"settlement-position",&settlement_record]),
                record_id:settlement_record,posting_id:position_posting,kind:"settlement_position".to_owned(),
                listing:listing(ticker),
                inputs:vec![("yes_count".to_owned(),yes_cnt.clone()),("no_count".to_owned(),no_cnt.clone())],
                effective_at:effective_at.clone(),order_id:None,
            } },
        });

        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: format!("settle:{ticker}"),
            amount: revenue,
            kind: "settlement_revenue".to_owned(),
            effective_at: effective_at.clone(),
        });

        if let Some(payout) = payout {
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
                    stated_underlying: None,
                });
        }
    }
    Ok(events)
}

fn decode_orders(
    channel: &str,
    account: &str,
    val: &Value,
    raw_payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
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
            context: Vec::new(),
            limit,
            size: view::OrderSize::for_listing(qty, &(listing(ticker))),
            filled: (Some(fill_count)).map(|amount| view::OrderSize::for_listing(amount, &(listing(ticker)))),
            terminal,
            status,
        }]);
    }

    // Live Kalshi V2 `CancelOrderV2Response`: `{order_id, reduced_by, client_order_id?, ts_ms}`
    if val.get("order_id").and_then(Value::as_str).is_some() && val.get("reduced_by").is_some() {
        if val.get("error").is_some_and(|error| !error.is_null()) {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "cancel response carries an error",
            ));
        }
        let order_id = val
            .get("order_id")
            .and_then(Value::as_str)
            .filter(|id| !id.is_empty())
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
        if reduced_by.is_negative() {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "negative canceled quantity",
            ));
        }
        let ts_ms = val
            .get("ts_ms")
            .and_then(Value::as_i64)
            .filter(|time| *time >= 0)
            .ok_or_else(|| {
                DecodeError::new(
                    ORIGIN,
                    channel,
                    "cancel response missing matching-engine ts_ms",
                )
            })?;
        let digest =
            String::from_utf8(view::source::sha256_digest(raw_payload).lower_hex()).expect("hex");
        let document = view::RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(
                b"order-cancellation",
                format!("{ORIGIN}/{account}/{channel}/{order_id}/{ts_ms}/{digest}").as_bytes(),
            )),
            raw_payload.to_vec(),
        );
        let source = document.version().clone();
        return Ok(vec![
            document.into_event(),
            Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                fact: view::AccountFact::OrderCancellation {
                    order_id: order_id.to_owned(),
                    client_order_id,
                    canceled_quantity: reduced_by,
                    effective_at: unix_millis_instant(ORIGIN, ts_ms),
                    source,
                },
            },
        ]);
    }

    let mut list: Vec<&Value> = Vec::new();
    if let Some(arr) = val.get("orders").and_then(Value::as_array) {
        for item in arr {
            // Batch create responses wrap each child under `{ "order": { ... } }`.
            if let Some(inner) = item.get("order").filter(|v| v.is_object()) {
                list.push(inner);
            } else if item.is_object() && item.get("error").is_none() {
                list.push(item);
            }
        }
    } else if let Some(single) = val.get("order") {
        list.push(single);
    } else {
        return Err(DecodeError::new(ORIGIN, channel, "missing order/orders"));
    }
    let mut events = Vec::new();
    for o in list {
        let native_account = json_subaccount(channel, account, o)?;
        let account = native_account.as_str();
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
        let qty = match o.get("initial_count_fp").or_else(|| o.get("initial_count")) {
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
        if let (Some(user), Some(subaccount), Some(exchange)) = (
            o.get("user_id").and_then(Value::as_str).filter(|user| !user.is_empty()),
            o.get("subaccount_number").and_then(Value::as_u64), o.get("exchange_index").and_then(Value::as_u64)) {
            let scope = serde_json::to_string(&(user, subaccount))
                .map_err(|_| DecodeError::new(ORIGIN, channel, "cannot retain native account coordinates"))?;
            events.push(Event::AccountEvidence { origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
                fact: view::AccountFact::NativeAccountScope { scope: Box::new(view::NativeAccountScope {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, account, "native-account", order_id, &scope, &exchange.to_string()]),
                    record_id: order_id.to_owned(), owner: Agreement::of(Scoped::of(b"kalshi member", user.as_bytes())),
                    account: Agreement::of(Scoped::of(b"kalshi member subaccount", scope.as_bytes())),
                    subaccount: Some(Agreement::of(Scoped::of(b"kalshi subaccount", format!("{account}/{subaccount}").as_bytes()))),
                    clearing: Agreement::of(Scoped::of(b"kalshi exchange", exchange.to_string().as_bytes())),
                    context: vec![term_param(b"subaccount_number", ParamValue::Scalar { value: Q::from_u64(subaccount) }),
                        term_param(b"exchange_index", ParamValue::Scalar { value: Q::from_u64(exchange) })],
                }) },
            });
        }
        if let (Some(executed), Some(maker), Some(taker), Some(updated)) = (filled.as_ref(),
            o.get("maker_fees_dollars").filter(|value| !value.is_null()),
            o.get("taker_fees_dollars").filter(|value| !value.is_null()),
            o.get("last_update_time").and_then(Value::as_str)) {
            let updated_at = parse_rfc3339(ORIGIN, updated).ok_or_else(||
                DecodeError::new(ORIGIN, channel, "invalid native order last_update_time"))?;
            let row = serde_json::to_string(o).map_err(|_| DecodeError::new(ORIGIN, channel, "cannot retain native order fee observation"))?;
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
                fact: view::AccountFact::OrderFeeStatement { statement: Box::new(view::OrderFeeStatement {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, account, "order-fee-statement", order_id, &row]),
                    record_id: order_id.to_owned(), order_id: order_id.to_owned(), terminal,
                    executed_quantity: executed.clone(), updated_at, fees: vec![
                        (view::TermRole::Maker, parse_q_value(ORIGIN, channel, "maker_fees_dollars", maker)?),
                        (view::TermRole::Taker, parse_q_value(ORIGIN, channel, "taker_fees_dollars", taker)?),
                    ],
                }) },
            });
        }
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(ticker),
            order_id: order_id.to_owned(),
            client_order_id,
            side,
            context: vec![("native_side".to_owned(), match side { Side::Buy => "bid", Side::Sell => "ask" }.to_owned()),
                ("native_price_field".to_owned(), limit_field.to_owned())],
            limit,
            size: view::OrderSize::for_listing(qty, &(listing(ticker))),
            filled: (filled).map(|amount| view::OrderSize::for_listing(amount, &(listing(ticker)))),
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
                    agreement: Agreement::of(Scoped::of(
                        b"kalshi series",
                        series_ticker.as_bytes(),
                    )),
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
        params.push(term_param(
            b"fee_multiplier",
            ParamValue::Scalar { value: q },
        ));
    }
    events.push(Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi event", ev_ticker.as_bytes())),
        params,
    });
    Ok(())
}

fn parse_stated_underlying(m: &Value) -> Option<StatedValue> {
    let exponents = exact::decimal::Exponents::UpTo { greatest: 64 };
    match m.get("expiration_value") {
        Some(Value::String(s)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                None
            } else {
                let value = exact::decimal::read(trimmed.as_bytes(), exponents);
                Some(StatedValue {
                    text: s.clone(),
                    value,
                })
            }
        }
        Some(Value::Number(n)) => {
            let text = n.to_string();
            let value = exact::decimal::read(text.as_bytes(), exponents);
            Some(StatedValue { text, value })
        }
        None
        | Some(Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_)) => None,
    }
}

fn push_inline_text_param(
    params: &mut Vec<Param>,
    m: &Value,
    field: &str,
    param_name: &[u8],
    source_reg: &[u8],
    ticker: &str,
) {
    if let Some(text) = m.get(field).and_then(Value::as_str) {
        if !text.is_empty() {
            params.push(term_param(
                param_name,
                ParamValue::Inline {
                    source: Source::of(Scoped::of(source_reg, ticker.as_bytes())),
                    text: Text::from_bytes(text.as_bytes()),
                },
            ));
        }
    }
}

fn push_instant_param(params: &mut Vec<Param>, m: &Value, field: &str, param_name: &[u8]) {
    if let Some(raw) = m.get(field).and_then(Value::as_str) {
        if let Some(inst) = parse_rfc3339("kalshi", raw) {
            params.push(term_param(param_name, ParamValue::Instant { value: inst }));
        }
    }
}

/// Fields on a Kalshi market object that represent live market state, mutable quotes/volume,
/// lifecycle status, or post-settlement outcomes — strictly excluded from `ListingDeclared`
/// constituting terms so declarations remain order-invariant before/after settlement and never
/// leak outcomes or live prices into E3 declaration inputs.
fn is_non_declaration_market_field(key: &str) -> bool {
    matches!(
        key,
        "status"
            | "result"
            | "settlement_value"
            | "settlement_value_dollars"
            | "settlement_ts"
            | "expiration_value"
            | "yes_bid"
            | "yes_ask"
            | "yes_bid_dollars"
            | "yes_ask_dollars"
            | "yes_bid_size"
            | "yes_ask_size"
            | "yes_bid_size_fp"
            | "yes_ask_size_fp"
            | "no_bid"
            | "no_ask"
            | "no_bid_dollars"
            | "no_ask_dollars"
            | "no_bid_size"
            | "no_ask_size"
            | "no_bid_size_fp"
            | "no_ask_size_fp"
            | "last_price"
            | "last_price_dollars"
            | "previous_price"
            | "previous_price_dollars"
            | "previous_yes_bid"
            | "previous_yes_bid_dollars"
            | "previous_yes_ask"
            | "previous_yes_ask_dollars"
            | "volume"
            | "volume_fp"
            | "volume_24h"
            | "volume_24h_fp"
            | "open_interest"
            | "open_interest_fp"
            | "liquidity"
            | "liquidity_dollars"
            | "updated_time"
    )
}

/// Constituting declaration fields explicitly decoded with canonical typed params above.
fn is_explicit_declaration_market_field(key: &str) -> bool {
    matches!(
        key,
        "ticker"
            | "event_ticker"
            | "exchange_index"
            | "market_type"
            | "settlement_bounds_type"
            | "strike_type"
            | "floor_strike"
            | "cap_strike"
            | "notional_value_dollars"
            | "price_ranges"
            | "fractional_trading_enabled"
            | "close_time"
            | "created_time"
            | "open_time"
            | "expiration_time"
            | "expected_expiration_time"
            | "latest_expiration_time"
            | "occurrence_datetime"
            | "fee_waiver_expiration_time"
            | "rules_primary"
            | "rules_secondary"
            | "title"
            | "subtitle"
            | "yes_sub_title"
            | "no_sub_title"
            | "early_close_condition"
            | "functional_strike"
            | "can_close_early"
            | "settlement_timer_seconds"
            | "price_level_structure"
            | "primary_participant_key"
            | "tick_size"
            | "response_price_units"
            | "mve_collection_ticker"
            | "custom_strike"
    )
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
    if let Some(kind) = m.get("fee_type_override").and_then(Value::as_str).filter(|value| !value.is_empty()) {
        params.push(term_param(b"fee_type", ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"kalshi fee_type", kind.as_bytes())),
        }));
    }
    if let Some(value) = m.get("fee_multiplier_override").filter(|value| !value.is_null()) {
        params.push(term_param(b"fee_multiplier", ParamValue::Scalar {
            value: parse_q_value(ORIGIN, channel, "fee_multiplier_override", value)?,
        }));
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
            // The publisher's FixedPointDollars schema explicitly means US dollars. Retain
            // that unit when its native notional field is present, rather than inferring a
            // denomination from an unrelated balance-precision rule downstream.
            params.push(term_param(
                b"quote_currency",
                ParamValue::Asset { asset: usd_asset() },
            ));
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
            params.push(term_param(
                b"price_tick",
                ParamValue::Scalar { value: tick },
            ));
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
    if let Some(can_close) = m.get("can_close_early").and_then(Value::as_bool) {
        params.push(term_param(
            b"can_close_early",
            ParamValue::Flag { value: can_close },
        ));
    }
    if let Some(timer) = m.get("settlement_timer_seconds").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "settlement_timer_seconds", timer)?;
        params.push(term_param(
            b"settlement_timer_seconds",
            ParamValue::Scalar { value: q },
        ));
    }
    if let Some(pls) = m.get("price_level_structure").and_then(Value::as_str) {
        if !pls.is_empty() {
            params.push(term_param(
                b"price_level_structure",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"kalshi price_level_structure",
                        pls.as_bytes(),
                    )),
                },
            ));
        }
    }
    if let Some(rpu) = m.get("response_price_units").and_then(Value::as_str) {
        if !rpu.is_empty() {
            params.push(term_param(
                b"response_price_units",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(
                        b"kalshi response_price_units",
                        rpu.as_bytes(),
                    )),
                },
            ));
        }
    }
    if let Some(ts) = m.get("tick_size").filter(|v| !v.is_null()) {
        let q = parse_q_value(ORIGIN, channel, "tick_size", ts)?;
        params.push(term_param(b"tick_size", ParamValue::Scalar { value: q }));
    }
    if let Some(mve_coll) = m.get("mve_collection_ticker").and_then(Value::as_str) {
        if !mve_coll.is_empty() {
            params.push(term_param(
                b"mve_collection_ticker",
                ParamValue::Agreement {
                    agreement: Agreement::of(Scoped::of(
                        b"kalshi mve_collection",
                        mve_coll.as_bytes(),
                    )),
                },
            ));
        }
    }

    // Constituting schedule instants.
    push_instant_param(&mut params, m, "close_time", b"close time");
    push_instant_param(&mut params, m, "created_time", b"created_time");
    push_instant_param(&mut params, m, "open_time", b"open_time");
    push_instant_param(&mut params, m, "expiration_time", b"expiration_time");
    push_instant_param(
        &mut params,
        m,
        "expected_expiration_time",
        b"expected_expiration_time",
    );
    push_instant_param(
        &mut params,
        m,
        "latest_expiration_time",
        b"latest_expiration_time",
    );
    push_instant_param(
        &mut params,
        m,
        "occurrence_datetime",
        b"occurrence_datetime",
    );
    push_instant_param(
        &mut params,
        m,
        "fee_waiver_expiration_time",
        b"fee_waiver_expiration_time",
    );

    // Constituting governing texts (inline verbatim sources).
    push_inline_text_param(
        &mut params,
        m,
        "rules_primary",
        b"primary rules",
        b"kalshi rules_primary",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "rules_secondary",
        b"secondary rules",
        b"kalshi rules_secondary",
        ticker,
    );
    push_inline_text_param(&mut params, m, "title", b"title", b"kalshi title", ticker);
    push_inline_text_param(
        &mut params,
        m,
        "subtitle",
        b"subtitle",
        b"kalshi subtitle",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "yes_sub_title",
        b"yes_sub_title",
        b"kalshi yes_sub_title",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "no_sub_title",
        b"no_sub_title",
        b"kalshi no_sub_title",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "early_close_condition",
        b"early_close_condition",
        b"kalshi early_close_condition",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "functional_strike",
        b"functional_strike",
        b"kalshi functional_strike",
        ticker,
    );
    push_inline_text_param(
        &mut params,
        m,
        "primary_participant_key",
        b"primary_participant_key",
        b"kalshi primary_participant_key",
        ticker,
    );

    // Structured `custom_strike` parameters (e.g. `round_digits`, `front_month_contract`, etc.).
    if let Some(cs) = m.get("custom_strike").filter(|v| !v.is_null()) {
        if let Some(obj) = cs.as_object() {
            for (ck, cv) in obj {
                if cv.is_null() {
                    continue;
                }
                let pname = format!("custom_strike.{ck}");
                match cv {
                    Value::Bool(b) => {
                        params.push(term_param(pname.as_bytes(), ParamValue::Flag { value: *b }));
                    }
                    Value::Number(_) => {
                        let q = parse_q_value(ORIGIN, channel, &pname, cv)?;
                        params.push(term_param(pname.as_bytes(), ParamValue::Scalar { value: q }));
                    }
                    Value::String(s) if !s.is_empty() => {
                        match parse_q_str(ORIGIN, channel, &pname, s) {
                            Ok(q) => {
                                params.push(term_param(
                                    pname.as_bytes(),
                                    ParamValue::Scalar { value: q },
                                ));
                            }
                            Err(_) => {
                                let reg = format!("kalshi {pname}");
                                params.push(term_param(
                                    pname.as_bytes(),
                                    ParamValue::Inline {
                                        source: Source::of(Scoped::of(
                                            reg.as_bytes(),
                                            ticker.as_bytes(),
                                        )),
                                        text: Text::from_bytes(s.as_bytes()),
                                    },
                                ));
                            }
                        }
                    }
                    Value::Array(_) | Value::Object(_) => {
                        let json_s = cv.to_string();
                        let reg = format!("kalshi {pname}");
                        params.push(term_param(
                            pname.as_bytes(),
                            ParamValue::Inline {
                                source: Source::of(Scoped::of(reg.as_bytes(), ticker.as_bytes())),
                                text: Text::from_bytes(json_s.as_bytes()),
                            },
                        ));
                    }
                    Value::String(_) | Value::Null => {}
                }
            }
        } else {
            let json_s = cs.to_string();
            params.push(term_param(
                b"custom_strike",
                ParamValue::Inline {
                    source: Source::of(Scoped::of(b"kalshi custom_strike", ticker.as_bytes())),
                    text: Text::from_bytes(json_s.as_bytes()),
                },
            ));
        }
    }

    // General lossless constituting-field walk: preserve EVERY additional non-null constituting
    // field Kalshi publishes (including fields added tomorrow) while strictly excluding mutable
    // quotes, volume/OI, lifecycle status, and post-settlement outcomes.
    if let Some(obj) = m.as_object() {
        for (k, v) in obj {
            if v.is_null()
                || is_explicit_declaration_market_field(k)
                || is_non_declaration_market_field(k)
            {
                continue;
            }
            let reg = format!("kalshi market_field:{k}");
            match v {
                Value::Bool(b) => {
                    params.push(term_param(k.as_bytes(), ParamValue::Flag { value: *b }));
                }
                Value::Number(_) => {
                    let q = parse_q_value(ORIGIN, channel, k, v)?;
                    params.push(term_param(k.as_bytes(), ParamValue::Scalar { value: q }));
                }
                Value::String(s) if !s.is_empty() => {
                    if let Some(inst) = parse_rfc3339("kalshi", s) {
                        params.push(term_param(
                            k.as_bytes(),
                            ParamValue::Instant { value: inst },
                        ));
                    } else {
                        params.push(term_param(
                            k.as_bytes(),
                            ParamValue::Inline {
                                source: Source::of(Scoped::of(reg.as_bytes(), ticker.as_bytes())),
                                text: Text::from_bytes(s.as_bytes()),
                            },
                        ));
                    }
                }
                Value::Array(_) | Value::Object(_) => {
                    let json_s = v.to_string();
                    params.push(term_param(
                        k.as_bytes(),
                        ParamValue::Inline {
                            source: Source::of(Scoped::of(reg.as_bytes(), ticker.as_bytes())),
                            text: Text::from_bytes(json_s.as_bytes()),
                        },
                    ));
                }
                Value::String(_) | Value::Null => {}
            }
        }
    }

    events.push(Event::ListingDeclared {
        listing: listing(ticker),
        constituting_source: source("kalshi_rulebook"),
        params,
        legs: Vec::new(),
    });
    // Emit venue lifecycle signal and (when payout value is present) determination.
    // Even finalized/settled markets with null `settlement_value_dollars` MUST emit their
    // `LifecycleSignal` carrying `result` and `settlement_ts` so downstream D4 denominators and
    // book-retirement invariants see every finalized listing without holes.
    let status = m.get("status").and_then(Value::as_str);
    let result_label = match m.get("result").and_then(Value::as_str) {
        Some(r) => r.to_owned(),
        None => String::new(),
    };
    let settlement_ts = m
        .get("settlement_ts")
        .and_then(Value::as_str)
        .and_then(|raw| parse_rfc3339("kalshi", raw));
    let lifecycle_kind = match status {
        Some("finalized" | "settled") => Some(LifecycleKind::Finalized),
        Some("closed") => Some(LifecycleKind::Closed),
        Some("halted" | "paused") => Some(LifecycleKind::Halted),
        _ => None,
    };
    if let Some(kind) = lifecycle_kind {
        events.push(Event::LifecycleSignal {
            origin: ORIGIN.to_owned(),
            target: listing(ticker),
            kind,
            detail: result_label.clone(),
            effective_at: settlement_ts,
        });
    }
    if matches!(status, Some("determined" | "finalized" | "settled")) {
        if let Some(sv) = m
            .get("settlement_value_dollars")
            .or_else(|| m.get("settlement_value"))
        {
            if !sv.is_null() {
                let payout = parse_q_value(ORIGIN, channel, "settlement_value", sv)?;
                events.push(Event::Determination {
                    listing: listing(ticker),
                    value: payout,
                    unit: usd_per_contract(),
                    basis: None,
                    label: result_label,
                    preliminary: status == Some("determined"),
                    stated_underlying: parse_stated_underlying(m),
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

fn push_series(channel: &str, events: &mut Vec<Event>, s: &Value, source: &exact::schema::SourceVersion)
    -> Result<(), DecodeError> {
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
        params.push(term_param(
            b"fee_multiplier",
            ParamValue::Scalar { value: q },
        ));
    }
    let agreement = Agreement::of(Scoped::of(b"kalshi series", ticker.as_bytes()));
    if let Some(updated) = s.get("last_updated_ts").and_then(Value::as_str) {
        let updated_at = parse_rfc3339(ORIGIN, updated)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid series last_updated_ts"))?;
        params.push(term_param(b"last_updated_ts", ParamValue::Instant { value: updated_at }));
    }
    let fee_params: Vec<_> = params.iter().filter(|parameter|
        matches!(parameter.quantity.id().code(), b"fee_type" | b"fee_multiplier")).cloned().collect();
    if !fee_params.is_empty() {
        // The Series schema calls last_updated_ts a metadata update, not a fee-effective date.
        // Only the fee-change endpoint supplies scheduled_ts revisions. This response reports
        // current parameters at its original observation cut and clock.
        events.push(Event::AgreementTermsObservation {
            agreement: agreement.clone(),
            observation: Box::new(view::AgreementTermsObservation {
                params: fee_params, source: source.clone(),
            }),
        });
    }
    events.push(Event::AgreementTerms { agreement, params });
    Ok(())
}

fn decode_series(channel: &str, account: &str, val: &Value, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let document = crate::accounting::native_document(ORIGIN, channel, account, payload);
    match val.get("series") {
        Some(Value::Array(list)) => {
            for s in list {
                push_series(channel, &mut events, s, document.version())?;
            }
            events.push(document.into_event());
            Ok(events)
        }
        Some(single @ Value::Object(_)) => {
            push_series(channel, &mut events, single, document.version())?;
            events.push(document.into_event());
            Ok(events)
        }
        _ => Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing series array or object",
        )),
    }
}

fn decode_series_fee_changes(channel: &str, account: &str, val: &Value, payload: &[u8])
    -> Result<Vec<Event>, DecodeError>
{
    let rows = val.get("series_fee_change_arr").and_then(Value::as_array)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing series fee change array"))?;
    let document = crate::accounting::native_document(ORIGIN, channel, account, payload);
    let mut events = Vec::new();
    for row in rows {
        let text = |name: &str| row.get(name).and_then(Value::as_str).filter(|value| !value.is_empty())
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("series fee change missing {name}")));
        let id = text("id")?;
        let series = text("series_ticker")?;
        let fee_type = text("fee_type")?;
        let effective_at = parse_rfc3339(ORIGIN, text("scheduled_ts")?)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid scheduled fee time"))?;
        let multiplier = parse_q_value(ORIGIN, channel, "fee_multiplier", row.get("fee_multiplier")
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "series fee change missing multiplier"))?)?;
        events.push(Event::AgreementTermsRevision {
            agreement: Agreement::of(Scoped::of(b"kalshi series", series.as_bytes())),
            revision: Box::new(view::AgreementTermsRevision {
                record_id: id.to_owned(), effective_at,
                params: vec![term_param(b"fee_type", ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi fee_type", fee_type.as_bytes())) }),
                    term_param(b"fee_multiplier", ParamValue::Scalar { value: multiplier })],
                source: document.version().clone(),
            }),
        });
    }
    events.push(document.into_event());
    Ok(events)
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

fn decode_positions(channel: &str, account: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut events = Vec::new();
    let mut recognized = false;
    if let Some(mpos) = val.get("market_positions").and_then(Value::as_array) {
        recognized = true;
        for p in mpos {
            let ticker = p
                .get("ticker")
                .or_else(|| p.get("market_ticker"))
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "position missing ticker"))?;
            let qty_v = p
                .get("position_fp")
                .or_else(|| p.get("position"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "position missing position_fp"))?;
            let qty = parse_q_value(ORIGIN, channel, "position_fp", qty_v)?;
            let cost_basis = match p
                .get("market_exposure_dollars")
                .or_else(|| p.get("position_cost_dollars"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "position_cost_dollars", v)?),
                None => None,
            };
            let realized_pnl = match p.get("realized_pnl_dollars").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "realized_pnl_dollars", v)?),
                None => None,
            };
            if channel == "rest/historical_positions" {
                let time = p.get("last_updated_ts").and_then(Value::as_str)
                    .ok_or_else(|| DecodeError::new(ORIGIN,channel,"settled position omitted its update time"))?;
                let updated_at = parse_rfc3339(ORIGIN,time)
                    .ok_or_else(|| DecodeError::new(ORIGIN,channel,"settled position has an invalid update time"))?;
                let field = |name: &str| p.get(name).filter(|value| !value.is_null())
                    .ok_or_else(|| DecodeError::new(ORIGIN,channel,format!("settled position omitted {name}")))
                    .and_then(|value| parse_q_value(ORIGIN,channel,name,value));
                let record_id = serde_json::to_string(&(ticker,time))
                    .map_err(|_| DecodeError::new(ORIGIN,channel,"cannot retain settled-position identity"))?;
                events.push(Event::AccountEvidence {
                    origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
                    fact: view::AccountFact::MarketPositionStatement { statement: Box::new(view::MarketPositionStatement {
                        occurrence_id: crate::accounting::identity(&[ORIGIN,account,"settled-position",&record_id]),
                        record_id, listing: listing(ticker), remaining_quantity: qty.clone(),
                        remaining_cost: field("market_exposure_dollars")?, total_traded: field("total_traded_dollars")?,
                        realized_pnl: field("realized_pnl_dollars")?, fees_paid: field("fees_paid_dollars")?, updated_at,
                    }) },
                });
            }
            events.push(Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: Some(usd_asset()),
                listing: listing(ticker),
                qty,
                cost_basis,
                realized_pnl,
                unrealized_pnl: None,
            });
        }
    }
    if let Some(epos) = val.get("event_positions").and_then(Value::as_array) {
        recognized = true;
        for ep in epos {
            let Some(ev_ticker) = ep.get("event_ticker").and_then(Value::as_str) else {
                continue;
            };
            for field in ["event_exposure_dollars", "realized_pnl_dollars"] {
                if let Some(value) = ep.get(field).filter(|value| !value.is_null()) {
                    events.push(account_value(channel, account,
                        Agreement::of(Scoped::of(b"kalshi event", ev_ticker.as_bytes())), field,
                        parse_q_value(ORIGIN, channel, field, value)?, None, ep)?);
                }
            }
        }
    }
    if !recognized {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "positions response missing market_positions/event_positions",
        ));
    }
    Ok(events)
}

fn decode_historical_cutoff(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let mut params = Vec::new();
    for (field, key) in [
        ("market_settled_ts", b"market_settled_cutoff".as_slice()),
        ("trades_created_ts", b"trades_created_cutoff".as_slice()),
        ("orders_updated_ts", b"orders_updated_cutoff".as_slice()),
        ("market_positions_last_updated_ts", b"market_positions_last_updated_cutoff".as_slice()),
    ] {
        if let Some(s) = val.get(field).and_then(Value::as_str) {
            if let Some(inst) = parse_rfc3339("kalshi", s) {
                params.push(term_param(key, ParamValue::Instant { value: inst }));
            }
        }
    }
    if params.is_empty() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "historical/cutoff missing cutoff timestamps",
        ));
    }
    Ok(vec![Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi exchange", b"historical_cutoff")),
        params,
    }])
}

fn decode_incentives(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(progs) = val.get("incentive_programs").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing incentive_programs array",
        ));
    };
    let ten_k = PosMag::from_u64(10_000).expect("10_000 != 0");
    let mut events = Vec::new();
    for prog in progs {
        let Some(ticker) = prog.get("market_ticker").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        if let Some(rew_v) = prog.get("period_reward").filter(|v| !v.is_null()) {
            let raw = parse_q_value(ORIGIN, channel, "period_reward", rew_v)?;
            let usd = raw.over(Sign::Pos, &exact::num::PosQ::whole(ten_k.clone()));
            params.push(term_param(
                b"incentive_period_reward_usd",
                ParamValue::Scalar { value: usd },
            ));
        }
        if let Some(ts_v) = prog
            .get("target_size_fp")
            .or_else(|| prog.get("target_size"))
            .filter(|v| !v.is_null())
        {
            let q = parse_q_value(ORIGIN, channel, "target_size_fp", ts_v)?;
            params.push(term_param(
                b"incentive_target_size",
                ParamValue::Scalar { value: q },
            ));
        }
        if let Some(bps_v) = prog.get("discount_factor_bps").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "discount_factor_bps", bps_v)?;
            params.push(term_param(
                b"incentive_discount_factor_bps",
                ParamValue::Scalar { value: q },
            ));
        }
        if let Some(s) = prog.get("start_date").and_then(Value::as_str) {
            if let Some(inst) = parse_rfc3339("kalshi", s) {
                params.push(term_param(
                    b"incentive_start",
                    ParamValue::Instant { value: inst },
                ));
            }
        }
        if let Some(s) = prog.get("end_date").and_then(Value::as_str) {
            if let Some(inst) = parse_rfc3339("kalshi", s) {
                params.push(term_param(
                    b"incentive_end",
                    ParamValue::Instant { value: inst },
                ));
            }
        }
        if !params.is_empty() {
            events.push(Event::AgreementTerms {
                agreement: listing(ticker),
                params,
            });
        }
    }
    Ok(events)
}

fn decode_rfqs(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(rfqs) = val.get("rfqs").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing rfqs array"));
    };
    let mut events = Vec::new();
    for r in rfqs {
        let rfq_id = r
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "rfq missing id"))?;
        let mut ticker = "";
        if let Some(t) = r
            .get("market_ticker")
            .or_else(|| r.get("event_ticker"))
            .and_then(Value::as_str)
        {
            ticker = t;
        }
        let qty = match r
            .get("contracts_fp")
            .or_else(|| r.get("contracts"))
            .filter(|v| !v.is_null())
        {
            Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.contracts", v)?),
            None => None,
        };
        let price = match r.get("target_cost_dollars").filter(|v| !v.is_null()) {
            Some(v) => Some(parse_q_value(
                ORIGIN,
                channel,
                "rfq.target_cost_dollars",
                v,
            )?),
            None => None,
        };
        let action = match r.get("status").and_then(Value::as_str) {
            Some("open") | None => RfqAction::Created,
            Some("closed" | "deleted" | "canceled" | "cancelled" | "expired") => RfqAction::Deleted,
            Some("executed" | "filled") => RfqAction::QuoteExecuted,
            Some("accepted") => RfqAction::QuoteAccepted,
            Some(other) => {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("unexpected Kalshi RFQ status {other:?}"),
                ))
            }
        };
        events.push(Event::RfqSignal {
            origin: ORIGIN.to_owned(),
            listing: listing(ticker),
            rfq_id: rfq_id.to_owned(),
            action,
            side: None,
            qty,
            price,
        });
    }
    Ok(events)
}

fn decode_subaccount_balances(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(list) = val.get("subaccount_balances").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing subaccount_balances array",
        ));
    };
    let mut events = Vec::new();
    for entry in list {
        let sub_num = entry
            .get("subaccount_number")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                DecodeError::new(
                    ORIGIN,
                    channel,
                    "subaccount balance missing subaccount_number",
                )
            })?;
        let bal = if let Some(s) = entry.get("balance").and_then(Value::as_str) {
            parse_q_str(ORIGIN, channel, "subaccount.balance", s)?
        } else if let Some(c) = entry.get("balance").and_then(Value::as_i64) {
            cents_to_q(c)
        } else {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "subaccount balance missing balance",
            ));
        };
        let exchange = entry.get("exchange_index").and_then(Value::as_u64)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "subaccount balance missing exchange index"))?;
        events.push(balance_component(channel, account, Some(sub_num), exchange, bal, entry)?);
    }
    let members = events.iter().filter_map(|event| {
        if let Event::AccountEvidence { fact: view::AccountFact::BalanceComponent { component }, .. } = event {
            Some(component.occurrence_id)
        } else { None }
    }).collect();
    let original = serde_json::to_string(val).map_err(|_| DecodeError::new(ORIGIN, channel, "cannot retain native component inventory"))?;
    let occurrence_id = crate::accounting::identity(&[ORIGIN, account, channel, "component-inventory", &original]);
    events.push(Event::AccountEvidence { origin: ORIGIN.to_owned(), account: account.to_owned(), asset: usd_asset(),
        fact: view::AccountFact::BalanceComponentInventory { inventory: Box::new(view::BalanceComponentInventory {
            occurrence_id, record_id: format!("component-inventory:{occurrence_id}"), members,
        }) },
    });
    Ok(events)
}

fn decode_subaccount_transfers(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(list) = val.get("transfers").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing transfers array"));
    };
    let mut events = Vec::new();
    for tr in list {
        let id = tr
            .get("transfer_id")
            .or_else(|| tr.get("id"))
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "transfer missing transfer_id"))?;
        let amt = if let Some(v) = tr.get("amount_dollars").filter(|v| !v.is_null()) {
            parse_q_value(ORIGIN, channel, "amount_dollars", v)?
        } else if let Some(c) = tr.get("amount").and_then(Value::as_i64) {
            cents_to_q(c)
        } else {
            return Err(DecodeError::new(ORIGIN, channel, "transfer missing amount"));
        };
        let from_sub = tr.get("from_subaccount").and_then(Value::as_u64);
        let to_sub = tr.get("to_subaccount").and_then(Value::as_u64);
        let effective_at = tr
            .get("created_ts")
            .and_then(Value::as_i64)
            .map(|ts| unix_secs_instant("kalshi", ts));
        if let Some(from_n) = from_sub {
            let acct = if from_n == 0 {
                account.to_owned()
            } else {
                format!("{account}:sub:{from_n}")
            };
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: acct,
                asset: usd_asset(),
                posting_id: format!("subxfer_out:{id}"),
                amount: amt.neg(),
                kind: "subaccount_transfer_out".to_owned(),
                effective_at: effective_at.clone(),
            });
        }
        if let Some(to_n) = to_sub {
            let acct = if to_n == 0 {
                account.to_owned()
            } else {
                format!("{account}:sub:{to_n}")
            };
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: acct,
                asset: usd_asset(),
                posting_id: format!("subxfer_in:{id}"),
                amount: amt,
                kind: "subaccount_transfer_in".to_owned(),
                effective_at,
            });
        }
    }
    Ok(events)
}

fn decode_account_limits(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let mut params = Vec::new();
    // Current Kalshi V2 live schema: `{"read":{"bucket_capacity":600,"refill_rate":200},"write":{...},"usage_tier":"basic"}`.
    for (section, cap_key, rate_key) in [
        (
            "read",
            b"read_bucket_capacity".as_slice(),
            b"read_refill_rate".as_slice(),
        ),
        (
            "write",
            b"write_bucket_capacity".as_slice(),
            b"write_refill_rate".as_slice(),
        ),
    ] {
        if let Some(obj) = val.get(section).and_then(Value::as_object) {
            if let Some(v) = obj.get("bucket_capacity").filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, "bucket_capacity", v)?;
                params.push(term_param(cap_key, ParamValue::Scalar { value: q }));
            }
            if let Some(v) = obj.get("refill_rate").filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, "refill_rate", v)?;
                params.push(term_param(rate_key, ParamValue::Scalar { value: q }));
            }
        }
    }
    // Legacy flat schema (`read_limit` / `write_limit`).
    for (field, key) in [
        ("read_limit", b"read_limit".as_slice()),
        ("write_limit", b"write_limit".as_slice()),
    ] {
        if let Some(v) = val.get(field).filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, field, v)?;
            params.push(term_param(key, ParamValue::Scalar { value: q }));
        }
    }
    if let Some(tier) = val.get("usage_tier").and_then(Value::as_str) {
        if !tier.is_empty() {
            params.push(term_param(
                b"usage_tier",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi usage_tier", tier.as_bytes())),
                },
            ));
        }
    }
    if params.is_empty() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "account/limits missing read/write limits",
        ));
    }
    Ok(vec![Event::AgreementTerms {
        agreement: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
        params,
    }])
}

fn decode_order_groups(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let groups = match val.get("order_groups") {
        Some(Value::Array(arr)) => arr.as_slice(),
        Some(Value::Null) | None if val.is_object() => return Ok(Vec::new()),
        _ => {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "invalid order_groups payload",
            ))
        }
    };
    let mut events = Vec::new();
    for g in groups {
        let gid = g
            .get("id")
            .or_else(|| g.get("order_group_id"))
            .and_then(Value::as_str)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "order_group missing id"))?;
        let mut params = Vec::new();
        if let Some(lim) = g
            .get("contracts_limit_fp")
            .or_else(|| g.get("contracts_limit"))
            .filter(|v| !v.is_null())
        {
            let q = parse_q_value(ORIGIN, channel, "contracts_limit", lim)?;
            params.push(term_param(
                b"contracts_limit",
                ParamValue::Scalar { value: q },
            ));
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi order_group", gid.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_ws(
    channel: &str,
    account: &str,
    stream_id: u64,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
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
        "market_lifecycle_v2" | "multivariate_market_lifecycle" | "cover_market_lifecycle" => {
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
                        stated_underlying: parse_stated_underlying(m),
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
                                stated_underlying: parse_stated_underlying(m),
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
                    let close_ts = m.get("close_ts").and_then(Value::as_i64).ok_or_else(|| {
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
                            params
                                .push(term_param(b"floor strike", ParamValue::Scalar { value: q }));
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
                    b"fee_type",
                    ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                    },
                ));
            }
            if let Some(fm) = m.get("fee_multiplier_override") {
                if !fm.is_null() {
                    let q = parse_q_value(ORIGIN, channel, "fee_multiplier_override", fm)?;
                    params.push(term_param(
                        b"fee_multiplier",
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
                if let Some(raw_val) = m.get(field).or_else(|| ms_obj.and_then(|ms| ms.get(field)))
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
            // Live Kalshi sends `"data"` (and optional `"avg_60s_data"`) either as a JSON-encoded
            // string (`"{\"type\":\"value\",\"time\":...,\"id\":\"NEARUSD_RTI\",\"value\":\"2.6253\"}"`)
            // or as a nested JSON object. Malformed JSON fails explicitly.
            let parse_embedded_obj = |field_name: &str| -> Result<Option<Value>, DecodeError> {
                match m.get(field_name) {
                    Some(Value::String(s)) => {
                        let v = serde_json::from_str::<Value>(s).map_err(|err| {
                            DecodeError::new(
                                ORIGIN,
                                channel,
                                format!("cfb malformed {field_name} json: {err}"),
                            )
                        })?;
                        if !v.is_object() {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                format!("cfb {field_name} json is not an object"),
                            ));
                        }
                        Ok(Some(v))
                    }
                    Some(Value::Object(_)) => Ok(m.get(field_name).cloned()),
                    Some(Value::Null) | None => Ok(None),
                    Some(_) => Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("cfb unexpected non-object {field_name} field"),
                    )),
                }
            };
            let parsed_data = parse_embedded_obj("data")?;
            let parsed_avg = parse_embedded_obj("avg_60s_data")?;
            let data_obj = parsed_data.as_ref();
            let avg_obj = parsed_avg.as_ref();
            let index = m
                .get("index_id")
                .and_then(Value::as_str)
                .or_else(|| m.get("symbol").and_then(Value::as_str))
                .or_else(|| data_obj.and_then(|d| d.get("id").and_then(Value::as_str)))
                .or_else(|| avg_obj.and_then(|a| a.get("id").and_then(Value::as_str)))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing index_id"))?;
            let val_field = m
                .get("value_usd")
                .or_else(|| m.get("value"))
                .or_else(|| data_obj.and_then(|d| d.get("value_usd").or_else(|| d.get("value"))))
                .or_else(|| avg_obj.and_then(|a| a.get("value_usd").or_else(|| a.get("value"))))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "cfb missing value_usd"))?;
            let value = parse_q_value(ORIGIN, channel, "cfb.value_usd", val_field)?;
            let valid_at = m
                .get("source_ts_ms")
                .and_then(Value::as_i64)
                .map(|ms| unix_millis_instant("cfbenchmarks", ms))
                .or_else(|| {
                    data_obj
                        .and_then(|d| d.get("time").or_else(|| d.get("timestamp")))
                        .and_then(Value::as_i64)
                        .map(|ms| unix_millis_instant("cfbenchmarks", ms))
                })
                .or_else(|| {
                    m.get("received_at")
                        .and_then(Value::as_i64)
                        .map(|ms| unix_millis_instant("cfbenchmarks", ms))
                })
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
        "pyth_value" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let sym = m
                .get("underlying_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "pyth_value missing underlying_ticker")
                })?;
            let vf = m
                .get("value_usd")
                .or_else(|| m.get("value"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "pyth_value missing value_usd"))?;
            let value = parse_q_value(ORIGIN, channel, "pyth.value_usd", vf)?;
            let valid_at = m
                .get("source_ts_ms")
                .and_then(Value::as_i64)
                .map(|ms| unix_millis_instant("pyth", ms));
            Ok(vec![Event::StreamTick {
                party: Party::of(Scoped::of(b"party", b"pyth")),
                quantity: Quantity::of(Scoped::of(b"pyth", sym.as_bytes())),
                stream_label: sym.to_owned(),
                value,
                unit: usd_unit(),
                valid_at,
            }])
        }
        "ebattle_scores" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let match_id = m
                .get("match_id")
                .or_else(|| m.get("event_id"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "ebattle_scores missing match_id")
                })?;
            let mut events = Vec::new();
            if let Some(data) = m.get("data").and_then(Value::as_object) {
                for (field, rv) in data {
                    if rv.is_number() {
                        if let Ok(q) = parse_q_value(ORIGIN, channel, field, rv) {
                            events.push(Event::StreamTick {
                                party: Party::of(Scoped::of(b"party", b"kalshi")),
                                quantity: Quantity::of(Scoped::of(
                                    b"kalshi ebattle",
                                    format!("{match_id}:{field}").as_bytes(),
                                )),
                                stream_label: "ebattle".to_owned(),
                                value: q,
                                unit: pure_unit(),
                                valid_at: None,
                            });
                        }
                    }
                }
            }
            if events.is_empty() {
                events.push(Event::LifecycleSignal {
                    origin: ORIGIN.to_owned(),
                    target: Agreement::of(Scoped::of(b"kalshi ebattle", match_id.as_bytes())),
                    kind: LifecycleKind::Activated,
                    detail: "ebattle_scores".to_owned(),
                    effective_at: None,
                });
            }
            Ok(events)
        }
        "fill" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let account = json_subaccount(channel, account, m)?;
            let fill_id = m
                .get("trade_id")
                .or_else(|| m.get("fill_id"))
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ws fill missing trade_id"))?;
            let order_id = m
                .get("order_id")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ws fill missing order_id"))?;
            let ticker = m
                .get("market_ticker")
                .or_else(|| m.get("ticker"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "ws fill missing market_ticker")
                })?;
            let (side, px_field) = resolve_kalshi_side(channel, m)?;
            let qty_v = m
                .get("count_fp")
                .or_else(|| m.get("count"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ws fill missing count"))?;
            let qty = parse_q_value(ORIGIN, channel, "count_fp", qty_v)?;
            let px_v = m
                .get(px_field)
                .or_else(|| m.get("yes_price_dollars"))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "ws fill missing price"))?;
            let price = parse_q_value(ORIGIN, channel, px_field, px_v)?;
            let fee = match m.get("fee_cost").filter(|v| !v.is_null()) {
                Some(v) => parse_q_value(ORIGIN, channel, "fee_cost", v)?,
                None => Q::zero(),
            };
            let effective_at = m
                .get("ts_ms")
                .and_then(Value::as_i64)
                .map(|ms| unix_millis_instant("kalshi", ms))
                .or_else(|| {
                    m.get("ts")
                        .and_then(Value::as_i64)
                        .map(|s| unix_secs_instant("kalshi", s))
                });
            let mut events = Vec::new();
            if m.get("fee_cost").is_some_and(|v| !v.is_null()) {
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
            }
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
            Ok(events)
        }
        "market_position" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .or_else(|| m.get("ticker"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "market_position missing market_ticker")
                })?;
            let qty_v = m
                .get("position_fp")
                .or_else(|| m.get("position"))
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, "market_position missing position_fp")
                })?;
            let qty = parse_q_value(ORIGIN, channel, "position_fp", qty_v)?;
            let cost_basis = match m.get("position_cost_dollars").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "position_cost_dollars", v)?),
                None => None,
            };
            let realized_pnl = match m.get("realized_pnl_dollars").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "realized_pnl_dollars", v)?),
                None => None,
            };
            let sub_acct = json_subaccount(channel, account, m)?;
            Ok(vec![Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: sub_acct,
                asset: Some(usd_asset()),
                listing: listing(ticker),
                qty,
                cost_basis,
                realized_pnl,
                unrealized_pnl: None,
            }])
        }
        "user_order" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let account = json_subaccount(channel, account, m)?;
            let order_id = m
                .get("order_id")
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "user_order missing order_id"))?;
            let ticker = m
                .get("ticker")
                .or_else(|| m.get("market_ticker"))
                .and_then(Value::as_str)
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "user_order missing ticker"))?;
            let (side, px_field) = resolve_kalshi_side(channel, m)?;
            let limit = match m
                .get(px_field)
                .or_else(|| m.get("yes_price_dollars"))
                .filter(|v| !v.is_null())
            {
                Some(v) => parse_q_value(ORIGIN, channel, px_field, v)?,
                None => Q::zero(),
            };
            let fill_cnt = match m
                .get("fill_count_fp")
                .or_else(|| m.get("fill_count"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "fill_count_fp", v)?),
                None => None,
            };
            let qty = match m
                .get("initial_count_fp")
                .or_else(|| m.get("initial_count"))
                .filter(|v| !v.is_null())
            {
                Some(v) => parse_q_value(ORIGIN, channel, "initial_count_fp", v)?,
                None => match (
                    &fill_cnt,
                    m.get("remaining_count_fp")
                        .or_else(|| m.get("remaining_count"))
                        .filter(|v| !v.is_null()),
                ) {
                    (Some(f), Some(rv)) => {
                        let rem = parse_q_value(ORIGIN, channel, "remaining_count_fp", rv)?;
                        f.add(&rem)
                    }
                    (Some(f), None) => f.clone(),
                    (None, Some(rv)) => parse_q_value(ORIGIN, channel, "remaining_count_fp", rv)?,
                    (None, None) => Q::zero(),
                },
            };
            let status = match m.get("status").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => "resting".to_owned(),
            };
            let terminal = matches!(status.as_str(), "executed" | "canceled" | "cancelled");
            let client_order_id = match m.get("client_order_id").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => String::new(),
            };
            Ok(vec![Event::OrderState {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                listing: listing(ticker),
                order_id: order_id.to_owned(),
                client_order_id,
                side,
                context: vec![("native_side".to_owned(), match side { Side::Buy => "bid", Side::Sell => "ask" }.to_owned()),
                    ("native_price_field".to_owned(), px_field.to_owned())],
                limit,
                size: view::OrderSize::for_listing(qty, &(listing(ticker))),
                filled: (fill_cnt).map(|amount| view::OrderSize::for_listing(amount, &(listing(ticker)))),
                terminal,
                status,
            }])
        }
        "rfq_created"
        | "rfq_deleted"
        | "quote_created"
        | "quote_accepted"
        | "quote_executed"
        | "rfq_batch_created"
        | "rfq_batch_deleted"
        | "rfq_batch_executed"
        | "rfq_batch_best_quotes"
        | "batch_quote_created"
        | "batch_quote_accepted"
        | "batch_quote_executed" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let rfq_id = m
                .get("id")
                .or_else(|| m.get("rfq_id"))
                .or_else(|| m.get("rfq_batch_id"))
                .or_else(|| m.get("quote_id"))
                .or_else(|| m.get("batch_quote_id"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, format!("{msg_type} missing identifier"))
                })?;
            let mut ticker = "";
            if let Some(t) = m
                .get("market_ticker")
                .or_else(|| m.get("event_ticker"))
                .and_then(Value::as_str)
            {
                ticker = t;
            }
            let action = match msg_type {
                "rfq_created" | "rfq_batch_created" | "rfq_batch_best_quotes" => RfqAction::Created,
                "rfq_deleted" | "rfq_batch_deleted" => RfqAction::Deleted,
                "quote_created" | "batch_quote_created" => RfqAction::QuoteCreated,
                "quote_accepted" | "batch_quote_accepted" => RfqAction::QuoteAccepted,
                "quote_executed" | "batch_quote_executed" | "rfq_batch_executed" => {
                    RfqAction::QuoteExecuted
                }
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected Kalshi communications msg_type {other:?}"),
                    ))
                }
            };
            let side = match m.get("accepted_side").and_then(Value::as_str) {
                Some("yes") => Some(Side::Buy),
                Some("no") => Some(Side::Sell),
                None | Some("") => None,
                Some(other) => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected Kalshi RFQ accepted_side {other:?}"),
                    ))
                }
            };
            let qty = match m
                .get("contracts_fp")
                .or_else(|| m.get("contracts_accepted_fp"))
                .or_else(|| m.get("yes_contracts_offered_fp"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.contracts", v)?),
                None => None,
            };
            let price = match m
                .get("yes_bid_dollars")
                .or_else(|| m.get("target_cost_dollars"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.price", v)?),
                None => None,
            };
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: rfq_id.to_owned(),
                action,
                side,
                qty,
                price,
            }])
        }
        "order_group_updates" => {
            let m = msg.ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing msg"))?;
            let gid = m
                .get("order_group_id")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new(
                        ORIGIN,
                        channel,
                        "order_group_updates missing order_group_id",
                    )
                })?;
            let event_type = m.get("event_type").and_then(Value::as_str).ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, "order_group_updates missing event_type")
            })?;
            let effective_at = m
                .get("ts_ms")
                .and_then(Value::as_i64)
                .map(|ms| unix_millis_instant("kalshi", ms));
            let kind = match event_type {
                "triggered" | "deleted" => LifecycleKind::Halted,
                "reset" => LifecycleKind::Resumed,
                "created" | "limit_updated" => LifecycleKind::Activated,
                other => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        format!("unexpected Kalshi order_group event_type {other:?}"),
                    ))
                }
            };
            Ok(vec![Event::LifecycleSignal {
                origin: ORIGIN.to_owned(),
                target: Agreement::of(Scoped::of(b"kalshi order_group", gid.as_bytes())),
                kind,
                detail: event_type.to_owned(),
                effective_at,
            }])
        }
        "subscribed"
        | "unsubscribed"
        | "ok"
        | "list_subscriptions"
        | "cfbenchmarks_value_indexlist"
        | "cfbenchmarks_value_5hz_indexlist"
        | "pyth_value_underlying_list"
        | "ebattle_scores_matchlist" => Ok(Vec::new()),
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
