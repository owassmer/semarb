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
use exact::num::{PosMag, Sign, Q};
use exact::schema::{BookExtent, BookLevel, Param, ParamValue, Side};
use exact::text::Text;
use serde_json::Value;
use view::{
    Event, LevelOp, LevelUpdate, LifecycleKind, OrderIntent, RfqAction, RfqDetails,
    RfqLegSelection, StatedValue,
};

use crate::num::{
    cents_to_q, parse_q_str, parse_q_value, parse_rfc3339, pure_unit, unix_micros_instant,
    unix_millis_instant, unix_secs_instant, usd_asset, usd_per_contract, usd_unit,
};
use crate::DecodeError;

const ORIGIN: &str = "kalshi";

pub(super) fn listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi market", ticker.as_bytes()))
}

fn source(code: &str) -> Source {
    Source::of(Scoped::of(b"kalshi source", code.as_bytes()))
}

/// The messages a Kalshi channel carries. A declaration binds each recorded channel to one of
/// them by name (`"kalshi.<name>"`, [`crate::Codecs`]); nothing here reads a channel's spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    /// WebSocket v2 deliveries: Predictions SBE v1 binary or JSON envelopes.
    Ws,
    Balance,
    Fills,
    Settlements,
    Deposits,
    Withdrawals,
    CreditHistory,
    Orders,
    /// Current positions: a mark on the live inventory.
    Positions,
    /// Archived positions of settled events: never a mark on the current inventory.
    ArchivedPositions,
    HistoricalCutoff,
    Incentives,
    IncentiveSchedules,
    DlpPrograms,
    MveCollections,
    SeriesFeeChanges,
    EventFeeChanges,
    Milestones,
    StructuredTargets,
    LiveDataBatch,
    /// Live game statistics; for one milestone where the declared channel grammar binds it.
    GameStats,
    Rfqs,
    SubaccountBalances,
    SubaccountTransfers,
    AccountLimits,
    OrderGroups,
    MarketsOrEvents,
    Series,
    /// A weather index page; the declared channel grammar binds the city.
    WeatherIndex,
    /// One market's REST orderbook; the declared channel grammar binds the ticker.
    RestOrderbook,
}

impl Reader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "ws" => Self::Ws,
            "balance" => Self::Balance,
            "fills" => Self::Fills,
            "settlements" => Self::Settlements,
            "deposits" => Self::Deposits,
            "withdrawals" => Self::Withdrawals,
            "credit_history" => Self::CreditHistory,
            "orders" => Self::Orders,
            "positions" => Self::Positions,
            "archived_positions" => Self::ArchivedPositions,
            "historical_cutoff" => Self::HistoricalCutoff,
            "incentives" => Self::Incentives,
            "incentive_schedules" => Self::IncentiveSchedules,
            "dlp_programs" => Self::DlpPrograms,
            "mve_collections" => Self::MveCollections,
            "series_fee_changes" => Self::SeriesFeeChanges,
            "event_fee_changes" => Self::EventFeeChanges,
            "milestones" => Self::Milestones,
            "structured_targets" => Self::StructuredTargets,
            "live_data_batch" => Self::LiveDataBatch,
            "game_stats" => Self::GameStats,
            "rfqs" => Self::Rfqs,
            "subaccount_balances" => Self::SubaccountBalances,
            "subaccount_transfers" => Self::SubaccountTransfers,
            "account_limits" => Self::AccountLimits,
            "order_groups" => Self::OrderGroups,
            "markets_or_events" => Self::MarketsOrEvents,
            "series" => Self::Series,
            "weather_index" => Self::WeatherIndex,
            "rest_orderbook" => Self::RestOrderbook,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Ws => "ws",
            Self::Balance => "balance",
            Self::Fills => "fills",
            Self::Settlements => "settlements",
            Self::Deposits => "deposits",
            Self::Withdrawals => "withdrawals",
            Self::CreditHistory => "credit_history",
            Self::Orders => "orders",
            Self::Positions => "positions",
            Self::ArchivedPositions => "archived_positions",
            Self::HistoricalCutoff => "historical_cutoff",
            Self::Incentives => "incentives",
            Self::IncentiveSchedules => "incentive_schedules",
            Self::DlpPrograms => "dlp_programs",
            Self::MveCollections => "mve_collections",
            Self::SeriesFeeChanges => "series_fee_changes",
            Self::EventFeeChanges => "event_fee_changes",
            Self::Milestones => "milestones",
            Self::StructuredTargets => "structured_targets",
            Self::LiveDataBatch => "live_data_batch",
            Self::GameStats => "game_stats",
            Self::Rfqs => "rfqs",
            Self::SubaccountBalances => "subaccount_balances",
            Self::SubaccountTransfers => "subaccount_transfers",
            Self::AccountLimits => "account_limits",
            Self::OrderGroups => "order_groups",
            Self::MarketsOrEvents => "markets_or_events",
            Self::Series => "series",
            Self::WeatherIndex => "weather_index",
            Self::RestOrderbook => "rest_orderbook",
        }
    }
}

/// Decode one Kalshi payload as the message its declaration names. `parameter` is what the
/// declared channel grammar binds, for the readers that take one. `use_yes_price` and `trade`
/// are the WebSocket reader's session state.
#[allow(clippy::too_many_arguments)]
pub(crate) fn read(
    reader: Reader,
    parameter: Option<&str>,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
    use_yes_price: bool,
    trade: &mut Option<crate::delivery::TradeDelivery>,
) -> Result<Vec<Event>, DecodeError> {
    if reader == Reader::Ws && !payload.is_empty() && payload[0] != b'{' {
        return crate::kalshi_sbe::decode_delivery(
            channel,
            account,
            stream_id,
            payload,
            use_yes_price,
            trade,
        );
    }
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    let bound = || {
        parameter.filter(|p| !p.is_empty()).ok_or_else(|| {
            DecodeError::new(
                ORIGIN,
                channel,
                "the declared reader takes a channel parameter and none was bound",
            )
        })
    };
    match reader {
        Reader::Ws => decode_ws(channel, account, stream_id, &val, use_yes_price, trade),
        Reader::Balance => decode_balance(channel, account, &val),
        Reader::Fills => decode_fills(channel, account, &val),
        Reader::Settlements => decode_settlements(channel, account, &val),
        Reader::Deposits => decode_deposits(channel, account, &val),
        Reader::Withdrawals => decode_withdrawals(channel, account, &val),
        Reader::CreditHistory => decode_credit_history(channel, account, &val),
        Reader::Orders => decode_orders(channel, account, &val, payload),
        Reader::Positions => decode_positions(channel, account, &val, false),
        Reader::ArchivedPositions => decode_positions(channel, account, &val, true),
        Reader::HistoricalCutoff => decode_historical_cutoff(channel, &val),
        Reader::Incentives => decode_incentives(channel, &val),
        Reader::IncentiveSchedules => decode_incentive_schedules(channel, &val),
        Reader::DlpPrograms => decode_dlp_programs(channel, &val),
        Reader::MveCollections => decode_mve_collections(channel, &val),
        Reader::SeriesFeeChanges => decode_series_fee_changes(channel, &val),
        Reader::EventFeeChanges => decode_event_fee_changes(channel, &val),
        Reader::Milestones => decode_milestones(channel, &val),
        Reader::StructuredTargets => decode_structured_targets(channel, &val),
        Reader::LiveDataBatch => decode_live_data_batch(channel, &val),
        Reader::GameStats => decode_live_data_game_stats(channel, parameter, &val),
        Reader::Rfqs => decode_rfqs(channel, &val),
        Reader::SubaccountBalances => decode_subaccount_balances(channel, account, &val),
        Reader::SubaccountTransfers => decode_subaccount_transfers(channel, account, &val),
        Reader::AccountLimits => decode_account_limits(channel, account, &val),
        Reader::OrderGroups => decode_order_groups(channel, account, &val),
        Reader::MarketsOrEvents => decode_markets_or_events(channel, &val),
        Reader::Series => decode_series(channel, &val),
        Reader::WeatherIndex => decode_weather_index(channel, bound()?, &val),
        Reader::RestOrderbook => decode_rest_orderbook(channel, stream_id, bound()?, &val),
    }
}

/// The messages a Kalshi Margin channel carries, bound by declaration (`"kalshi-margin.<name>"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MarginReader {
    /// Native `kalshi.margin.sbe.v1` binary deliveries or JSON lifecycle and control envelopes.
    Ws,
    Markets,
    RiskParameters,
    CorporateActions,
    ExchangeStatus,
    FundingHistorical,
    Trades,
}

impl MarginReader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "ws" => Self::Ws,
            "markets" => Self::Markets,
            "risk_parameters" => Self::RiskParameters,
            "corporate_actions" => Self::CorporateActions,
            "exchange_status" => Self::ExchangeStatus,
            "funding_historical" => Self::FundingHistorical,
            "trades" => Self::Trades,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Ws => "ws",
            Self::Markets => "markets",
            Self::RiskParameters => "risk_parameters",
            Self::CorporateActions => "corporate_actions",
            Self::ExchangeStatus => "exchange_status",
            Self::FundingHistorical => "funding_historical",
            Self::Trades => "trades",
        }
    }
}

/// Decode one Kalshi Margin Perpetuals payload as the message its declaration names.
pub(crate) fn read_margin(
    reader: MarginReader,
    channel: &str,
    account: &str,
    stream_id: u64,
    payload: &[u8],
) -> Result<Vec<Event>, DecodeError> {
    if reader == MarginReader::Ws && !payload.is_empty() && payload[0] != b'{' {
        return crate::kalshi_margin_sbe::decode_sbe(channel, account, stream_id, payload);
    }
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new("kalshi-margin", channel, format!("json: {err}")))?;
    match reader {
        MarginReader::Markets => decode_margin_markets(channel, stream_id, &val),
        MarginReader::RiskParameters => decode_margin_risk_parameters(channel, &val),
        MarginReader::CorporateActions => decode_margin_corporate_actions(channel, &val),
        MarginReader::ExchangeStatus => decode_margin_exchange_status(channel, &val),
        MarginReader::FundingHistorical => decode_margin_funding_historical(channel, &val),
        MarginReader::Trades => decode_margin_trades(channel, &val),
        MarginReader::Ws => decode_margin_ws_json(channel, stream_id, &val),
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
                events.push(Event::AccountTerms {
                    replace_scope: false,
                    origin: ORIGIN.to_owned(),
                    account: account.to_owned(),
                    scope: Agreement::of(Scoped::of(b"shard", idx.to_string().as_bytes())),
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
        let dep_amount = cents_to_q(cents);
        let dep_posting_id = format!("dep:{id}");
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: dep_posting_id.clone(),
            amount: dep_amount.clone(),
            kind: "deposit".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, account, "deposit", id]),
                    record_id: id.to_owned(),
                    posting_id: dep_posting_id,
                    kind: "cash_transfer".to_owned(),
                    listing: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
                    inputs: vec![
                        ("instructed_amount".to_owned(), dep_amount),
                        ("direction".to_owned(), Q::one()),
                    ],
                    effective_at: effective_at.clone(),
                    order_id: None,
                },
            },
        });
        if fee_cents != 0 {
            let fee_amount = cents_to_q(fee_cents);
            let fee_posting_id = format!("dep_fee:{id}");
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                posting_id: fee_posting_id.clone(),
                amount: fee_amount.neg(),
                kind: "deposit_fee".to_owned(),
                effective_at: effective_at.clone(),
            });
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                fact: view::AccountFact::PostingInputs {
                    posting: view::PostingInputs {
                        occurrence_id: crate::accounting::identity(&[
                            ORIGIN,
                            account,
                            "deposit_fee",
                            id,
                        ]),
                        record_id: id.to_owned(),
                        posting_id: fee_posting_id,
                        kind: "cash_transfer".to_owned(),
                        listing: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
                        inputs: vec![
                            ("instructed_amount".to_owned(), fee_amount),
                            ("direction".to_owned(), Q::one().neg()),
                        ],
                        effective_at,
                        order_id: None,
                    },
                },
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
        let wd_amount = cents_to_q(total_cents);
        let wd_posting_id = format!("wd:{id}");
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: wd_posting_id.clone(),
            amount: wd_amount.neg(),
            kind: "withdrawal".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[
                        ORIGIN,
                        account,
                        "withdrawal",
                        id,
                    ]),
                    record_id: id.to_owned(),
                    posting_id: wd_posting_id,
                    kind: "cash_transfer".to_owned(),
                    listing: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
                    inputs: vec![
                        ("instructed_amount".to_owned(), wd_amount),
                        ("direction".to_owned(), Q::one().neg()),
                    ],
                    effective_at,
                    order_id: None,
                },
            },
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
        let cr_posting_id = format!("credit:{id}");
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: cr_posting_id.clone(),
            amount: amount.clone(),
            kind: "credit".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: crate::accounting::identity(&[ORIGIN, account, "credit", id]),
                    record_id: id.to_owned(),
                    posting_id: cr_posting_id,
                    kind: "cash_transfer".to_owned(),
                    listing: Agreement::of(Scoped::of(b"kalshi account", account.as_bytes())),
                    inputs: vec![
                        ("instructed_amount".to_owned(), amount),
                        ("direction".to_owned(), Q::one()),
                    ],
                    effective_at,
                    order_id: None,
                },
            },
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
            asset,
            listing,
            trade_id,
            order_id,
            price,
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
        let occurrence_id = crate::accounting::identity(&[origin, account, "fill", trade_id]);
        positions.push(Event::AccountEvidence{
            origin:origin.clone(),account:account.clone(),asset:asset.clone(),
            fact:view::AccountFact::ExecutionPosting{order_id:order_id.clone(),trade_id:trade_id.clone(),posting_id:format!("fill_f:{trade_id}")},
        });
        positions.push(Event::AccountEvidence {
            origin: origin.clone(),
            account: account.clone(),
            asset: asset.clone(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id,
                    record_id: trade_id.clone(),
                    posting_id: format!("fill_p:{trade_id}"),
                    kind: "execution_principal".to_owned(),
                    listing: listing.clone(),
                    inputs: vec![
                        ("quantity".to_owned(), qty.clone()),
                        ("execution_price".to_owned(), price.clone()),
                    ],
                    effective_at: effective_at.clone(),
                    order_id: Some(order_id.clone()),
                },
            },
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
                    occurrence_id,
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

fn resolve_kalshi_side(
    channel: &str,
    obj: &Value,
) -> Result<(Side, OrderIntent, &'static str), DecodeError> {
    let action = obj.get("action").and_then(Value::as_str);
    let side = obj.get("side").and_then(Value::as_str);
    // On Kalshi V2 fills/orders, `outcome_side` ("yes" | "no") is authoritative for the actual
    // contract leg acquired and price field (`yes_price_dollars` vs `no_price_dollars`); for
    // example, an ask on the YES book fills as `action="sell", side="no", outcome_side="no"`
    // (buying NO at `no_price_dollars`).
    if let Some(outcome) = obj.get("outcome_side").and_then(Value::as_str) {
        return match outcome {
            "yes" => {
                let intent = if matches!((action, side), (Some("sell"), Some("no"))) {
                    OrderIntent::SellShort
                } else {
                    OrderIntent::BuyLong
                };
                Ok((Side::Buy, intent, "yes_price_dollars"))
            }
            "no" => {
                let intent = if matches!((action, side), (Some("sell"), Some("yes"))) {
                    OrderIntent::SellLong
                } else {
                    OrderIntent::BuyShort
                };
                Ok((Side::Sell, intent, "no_price_dollars"))
            }
            other => Err(DecodeError::new(
                ORIGIN,
                channel,
                format!("unexpected outcome_side {other:?}"),
            )),
        };
    }
    // Derive outcome exposure and 4-way intent from `(action, side)` when `outcome_side` is absent:
    // buy YES / sell NO -> YES exposure (`yes_price_dollars`);
    // buy NO / sell YES -> NO exposure (`no_price_dollars`).
    match (action, side) {
        (Some("buy") | None, Some("yes")) | (None, Some("bid")) => {
            Ok((Side::Buy, OrderIntent::BuyLong, "yes_price_dollars"))
        }
        (Some("sell"), Some("no")) => Ok((Side::Buy, OrderIntent::SellShort, "yes_price_dollars")),
        (Some("buy") | None, Some("no")) | (None, Some("ask")) => {
            Ok((Side::Sell, OrderIntent::BuyShort, "no_price_dollars"))
        }
        (Some("sell"), Some("yes")) => Ok((Side::Sell, OrderIntent::SellLong, "no_price_dollars")),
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
        let account = json_subaccount(channel, account, f)?;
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
        let (side, order_intent, px_field) = resolve_kalshi_side(channel, f)?;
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
            intent: order_intent,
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

        let settle_posting_id = format!("settle:{ticker}");
        let pair_posting_id = format!("pair:{ticker}");
        let res_pos_id = format!("resolution:{ticker}");
        let settle_rev_occ_id =
            crate::accounting::identity(&[ORIGIN, account, "settlement-revenue", ticker]);
        let settle_pair_occ_id =
            crate::accounting::identity(&[ORIGIN, account, "settlement-pair", ticker]);
        let settle_pos_occ_id =
            crate::accounting::identity(&[ORIGIN, account, "settlement-position", ticker]);
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: settle_posting_id.clone(),
            amount: revenue,
            kind: "settlement_revenue".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            posting_id: pair_posting_id.clone(),
            amount: yes_cnt.min(&no_cnt),
            kind: "pair_redemption".to_owned(),
            effective_at: effective_at.clone(),
        });
        events.push(Event::AccountEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            fact: view::AccountFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: settle_pair_occ_id,
                    record_id: ticker.to_owned(),
                    posting_id: pair_posting_id,
                    kind: "pair_redemption".to_owned(),
                    listing: listing(ticker),
                    inputs: vec![
                        ("yes_count".to_owned(), yes_cnt.clone()),
                        ("no_count".to_owned(), no_cnt.clone()),
                    ],
                    effective_at: effective_at.clone(),
                    order_id: None,
                },
            },
        });
        let payouts: Option<(Q, Q)> = match s.get("market_result").and_then(Value::as_str) {
            Some("yes") => Some((Q::one(), Q::zero())),
            Some("no") => Some((Q::zero(), Q::one())),
            Some("scalar") => {
                if let Some(vd) = s.get("value_dollars").filter(|v| !v.is_null()) {
                    let yp = parse_q_value(ORIGIN, channel, "value_dollars", vd)?;
                    Some((yp.clone(), Q::one().sub(&yp)))
                } else if let Some(vc) = s.get("value").and_then(Value::as_i64) {
                    let yp = cents_to_q(vc);
                    Some((yp.clone(), Q::one().sub(&yp)))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((yp, np)) = payouts {
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: usd_asset(),
                fact: view::AccountFact::PostingInputs {
                    posting: view::PostingInputs {
                        occurrence_id: settle_rev_occ_id,
                        record_id: ticker.to_owned(),
                        posting_id: settle_posting_id,
                        kind: "settlement_revenue".to_owned(),
                        listing: listing(ticker),
                        inputs: vec![
                            ("yes_count".to_owned(), yes_cnt.clone()),
                            ("yes_payout".to_owned(), yp),
                            ("no_count".to_owned(), no_cnt.clone()),
                            ("no_payout".to_owned(), np),
                        ],
                        effective_at: effective_at.clone(),
                        order_id: None,
                    },
                },
            });
        }
        events.push(Event::PositionEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            fact: view::PositionFact::Posting {
                listing: listing(ticker),
                posting_id: res_pos_id.clone(),
                quantity: no_cnt.sub(&yes_cnt),
            },
        });
        events.push(Event::PositionEvidence {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            fact: view::PositionFact::PostingInputs {
                posting: view::PostingInputs {
                    occurrence_id: settle_pos_occ_id,
                    record_id: ticker.to_owned(),
                    posting_id: res_pos_id,
                    kind: "settlement_position".to_owned(),
                    listing: listing(ticker),
                    inputs: vec![
                        ("yes_count".to_owned(), yes_cnt),
                        ("no_count".to_owned(), no_cnt),
                    ],
                    effective_at,
                    order_id: None,
                },
            },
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
                    stated_underlying: None,
                });
            }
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
            intent: OrderIntent::BuyLong,
            limit,
            qty,
            filled: Some(fill_count),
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
        let (side, order_intent, limit_field) = resolve_kalshi_side(channel, o)?;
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
        events.push(Event::OrderState {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: usd_asset(),
            listing: listing(ticker),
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
            | "close_ts"
            | "open_ts"
            | "expected_expiration_ts"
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
    // A creation message can name both sides without publishing the
    // price bands (multivariate markets). Settlement and tick evidence
    // are independent.
    if m.get("notional_value_dollars").is_none_or(Value::is_null)
        && m.get("market_type").is_none_or(|v| v == "binary")
        && ["yes_sub_title", "no_sub_title"]
            .iter()
            .all(|key| m.get(key).is_some_and(Value::is_string))
    {
        params.push(term_param(
            b"payoff sides",
            ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"kalshi payoff sides", b"yes_no")),
            },
        ));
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

    // Lifecycle messages publish epoch seconds. REST uses RFC 3339.
    for (key, name) in [
        ("close_ts", b"close time".as_slice()),
        ("open_ts", b"open_time".as_slice()),
        (
            "expected_expiration_ts",
            b"expected_expiration_time".as_slice(),
        ),
    ] {
        if let Some(raw) = m.get(key).filter(|v| !v.is_null()) {
            let seconds = raw
                .as_i64()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("invalid {key}")))?;
            if key == "expected_expiration_ts" && seconds == 0 {
                continue;
            }
            params.push(term_param(
                name,
                ParamValue::Instant {
                    value: unix_secs_instant(ORIGIN, seconds),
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
        params.push(term_param(
            b"fee_multiplier",
            ParamValue::Scalar { value: q },
        ));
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

fn decode_positions(
    channel: &str,
    account: &str,
    val: &Value,
    archived: bool,
) -> Result<Vec<Event>, DecodeError> {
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
            // An archive reports settled rows. They must never replace
            // a current inventory mark, including during a handoff retry.
            if archived {
                let mut params = vec![term_param(b"position", ParamValue::Scalar { value: qty })];
                if let Some(value) = cost_basis {
                    params.push(term_param(b"exposure", ParamValue::Scalar { value }));
                }
                if let Some(value) = realized_pnl {
                    params.push(term_param(b"realized_pnl", ParamValue::Scalar { value }));
                }
                events.push(Event::AccountTerms {
                    replace_scope: false,
                    origin: ORIGIN.to_owned(),
                    account: json_subaccount(channel, account, p)?,
                    scope: Agreement::of(Scoped::of(
                        b"kalshi archived position",
                        ticker.as_bytes(),
                    )),
                    params,
                });
                continue;
            }
            events.push(Event::PositionAttested {
                origin: ORIGIN.to_owned(),
                account: json_subaccount(channel, account, p)?,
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
            let mut params = Vec::new();
            if let Some(v) = ep.get("event_exposure_dollars").filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, "event_exposure_dollars", v)?;
                params.push(term_param(
                    b"event_exposure",
                    ParamValue::Scalar { value: q },
                ));
            }
            if let Some(v) = ep.get("realized_pnl_dollars").filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, "realized_pnl_dollars", v)?;
                params.push(term_param(
                    b"event_realized_pnl",
                    ParamValue::Scalar { value: q },
                ));
            }
            if !params.is_empty() {
                events.push(Event::AccountTerms {
                    replace_scope: false,
                    origin: ORIGIN.to_owned(),
                    account: json_subaccount(channel, account, ep)?,
                    scope: Agreement::of(Scoped::of(
                        if archived {
                            b"kalshi archived event"
                        } else {
                            b"kalshi event"
                        },
                        ev_ticker.as_bytes(),
                    )),
                    params,
                });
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
        (
            "market_positions_last_updated_ts",
            b"market_positions_last_updated_cutoff".as_slice(),
        ),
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
        let target_cost = match r.get("target_cost_dollars").filter(|v| !v.is_null()) {
            Some(v) => Some(parse_q_value(
                ORIGIN,
                channel,
                "rfq.target_cost_dollars",
                v,
            )?),
            None => None,
        };
        let allowed_leg_misses = r
            .get("allowed_leg_misses")
            .and_then(Value::as_u64)
            .filter(|&v| v <= u64::from(u8::MAX))
            .map(|v| u8::try_from(v).expect("bounded by u8::MAX"));
        let mut legs = Vec::new();
        if let Some(arr) = r.get("mve_selected_legs").and_then(Value::as_array) {
            for leg in arr {
                let mut mk = "";
                if let Some(s) = leg.get("market_ticker").and_then(Value::as_str) {
                    mk = s;
                }
                let ev = leg
                    .get("event_ticker")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(ToOwned::to_owned);
                let side = match leg.get("side").and_then(Value::as_str) {
                    Some("yes") => Some(Side::Buy),
                    Some("no") => Some(Side::Sell),
                    _ => None,
                };
                let yes_settlement_value = match leg
                    .get("yes_settlement_value_dollars")
                    .filter(|v| !v.is_null())
                {
                    Some(v) => Some(parse_q_value(
                        ORIGIN,
                        channel,
                        "rfq.leg.yes_settlement_value_dollars",
                        v,
                    )?),
                    None => None,
                };
                legs.push(RfqLegSelection {
                    event_id: ev,
                    market_id: mk.to_owned(),
                    listing: Some(listing(mk)),
                    side,
                    yes_settlement_value,
                });
            }
        }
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
            price: None,
            details: Some(Box::new(RfqDetails {
                batch_id: r
                    .get("rfq_batch_id")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(ToOwned::to_owned),
                collection_id: r
                    .get("mve_collection_ticker")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(ToOwned::to_owned),
                allowed_leg_misses,
                legs,
                target_cost_excludes_fees: r
                    .get("target_cost_excludes_fees")
                    .and_then(Value::as_bool),
                target_cost,
                ..RfqDetails::default()
            })),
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
        // Subaccount 0 is the primary account (already attested via rest/balance); non-zero
        // subaccounts occupy orthogonal `{account}:sub:{n}` coordinates.
        let sub_acct = if sub_num == 0 {
            account.to_owned()
        } else {
            format!("{account}:sub:{sub_num}")
        };
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: sub_acct,
            asset: usd_asset(),
            total_cash: Some(bal.clone()),
            available: Some(bal),
            hold: None,
            net_liquidation: None,
        });
    }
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
    Ok(vec![Event::AccountTerms {
        replace_scope: false,
        origin: ORIGIN.to_owned(),
        account: account.to_owned(),
        scope: Agreement::of(Scoped::of(b"account", b"limits")),
        params,
    }])
}

fn decode_order_groups(
    channel: &str,
    account: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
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
        events.push(Event::AccountTerms {
            replace_scope: false,
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            scope: Agreement::of(Scoped::of(b"kalshi order_group", gid.as_bytes())),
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
    use_yes_price: bool,
    trade: &mut Option<crate::delivery::TradeDelivery>,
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
            let msg_yes_mode = use_yes_price
                || m.get("use_yes_price").and_then(Value::as_bool) == Some(true)
                || val.get("use_yes_price").and_then(Value::as_bool) == Some(true);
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
                !msg_yes_mode,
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
            let msg_yes_mode = use_yes_price
                || m.get("use_yes_price").and_then(Value::as_bool) == Some(true)
                || val.get("use_yes_price").and_then(Value::as_bool) == Some(true);
            let (side, price) = match side_str {
                "yes" => (Side::Buy, raw_px),
                "no" => (
                    Side::Sell,
                    if msg_yes_mode {
                        raw_px
                    } else {
                        Q::one().sub(&raw_px)
                    },
                ),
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
            let mut side = None;
            for (field, buy, sell) in [
                ("taker_outcome_side", "yes", "no"),
                ("taker_side", "yes", "no"),
                ("taker_book_side", "bid", "ask"),
            ] {
                let Some(raw) = m.get(field) else {
                    continue;
                };
                let current = match raw.as_str() {
                    Some(x) if x == buy => Side::Buy,
                    Some(x) if x == sell => Side::Sell,
                    _ => {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            "unknown taker orientation",
                        ))
                    }
                };
                if side.replace(current).is_some_and(|old| old != current) {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "contradictory taker orientation",
                    ));
                }
            }
            let precise = m.get("ts_ms").and_then(Value::as_i64);
            let event_ts = match precise {
                Some(ms) if ms > 0 => Some(unix_millis_instant(ORIGIN, ms)),
                Some(_) => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "invalid trade event timestamp",
                    ))
                }
                None => m
                    .get("ts")
                    .and_then(Value::as_i64)
                    .filter(|s| *s > 0)
                    .map(|s| unix_secs_instant(ORIGIN, s)),
            };
            let sent = val
                .get("sending_ts_ms")
                .and_then(Value::as_i64)
                .filter(|&ms| ms > 0);
            let sending_ts = sent.map(|ms| unix_millis_instant(ORIGIN, ms));
            if let (Some(false), Some(sid), Some(event), Some(sent)) = (
                m.get("is_block_trade").and_then(Value::as_bool),
                val["sid"].as_u64(),
                precise,
                sent,
            ) {
                if !trade_id.is_empty()
                    && !ticker.is_empty()
                    && side.is_some()
                    && qty.is_positive()
                    && !price.is_negative()
                    && price.compare(&Q::one()) != exact::num::Cmp::Greater
                    && m.get("ts").is_none_or(|s| s.as_i64() == Some(event / 1000))
                    && val.get("seq").is_none_or(|s| s.is_u64())
                {
                    *trade = crate::delivery::TradeDelivery::from_millis(
                        stream_id, sid, seq, event, sent,
                    );
                }
            }
            Ok(vec![Event::TradePrint {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                side,
                price,
                qty,
                trade_id,
                event_ts,
                sending_ts,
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
                "created"
                | "metadata_updated"
                | "price_level_structure_updated"
                | "close_date_updated" => {
                    if event_type == "close_date_updated"
                        && m.get("close_ts").and_then(Value::as_i64).is_none()
                    {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            "close_date_updated missing close_ts",
                        ));
                    }
                    if event_type == "price_level_structure_updated"
                        && m.get("price_level_structure")
                            .and_then(Value::as_str)
                            .is_none()
                    {
                        return Err(DecodeError::new(
                            ORIGIN,
                            channel,
                            "price_level_structure_updated missing price_level_structure",
                        ));
                    }
                    // Lifecycle declarations carry the same constituting fields as
                    // the catalogue, split across the message and additional_metadata.
                    let mut market = match m.get("additional_metadata") {
                        Some(Value::Object(meta)) => meta.clone(),
                        None | Some(Value::Null) => serde_json::Map::new(),
                        _ => {
                            return Err(DecodeError::new(
                                ORIGIN,
                                channel,
                                "invalid additional_metadata",
                            ))
                        }
                    };
                    for (key, value) in m
                        .as_object()
                        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid lifecycle"))?
                    {
                        if !matches!(
                            key.as_str(),
                            "event_type" | "market_ticker" | "additional_metadata"
                        ) {
                            market.insert(key.clone(), value.clone());
                        }
                    }
                    market.insert("ticker".into(), Value::String(ticker.to_owned()));
                    let mut events = Vec::new();
                    push_market(channel, &mut events, &Value::Object(market), None, None)?;
                    Ok(events)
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
            let (side, order_intent, px_field) = resolve_kalshi_side(channel, m)?;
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
                intent: order_intent,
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
            let (side, order_intent, px_field) = resolve_kalshi_side(channel, m)?;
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
                intent: order_intent,
                limit,
                qty,
                filled: fill_cnt,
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
            let yes_bid = match m.get("yes_bid_dollars").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.yes_bid_dollars", v)?),
                None => None,
            };
            let no_bid = match m.get("no_bid_dollars").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.no_bid_dollars", v)?),
                None => None,
            };
            let yes_qty = match m.get("yes_contracts_offered_fp").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.yes_qty", v)?),
                None => None,
            };
            let no_qty = match m.get("no_contracts_offered_fp").filter(|v| !v.is_null()) {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.no_qty", v)?),
                None => None,
            };
            let target_cost = match m
                .get("target_cost_dollars")
                .or_else(|| m.get("rfq_target_cost_dollars"))
                .filter(|v| !v.is_null())
            {
                Some(v) => Some(parse_q_value(ORIGIN, channel, "rfq.target_cost", v)?),
                None => None,
            };
            let allowed_leg_misses = m
                .get("allowed_leg_misses")
                .and_then(Value::as_u64)
                .filter(|&v| v <= u64::from(u8::MAX))
                .map(|v| u8::try_from(v).expect("bounded by u8::MAX"));
            let mut legs = Vec::new();
            if let Some(arr) = m.get("mve_selected_legs").and_then(Value::as_array) {
                for leg in arr {
                    let mut mk = "";
                    if let Some(s) = leg.get("market_ticker").and_then(Value::as_str) {
                        mk = s;
                    }
                    let ev = leg
                        .get("event_ticker")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned);
                    let leg_side = match leg.get("side").and_then(Value::as_str) {
                        Some("yes") => Some(Side::Buy),
                        Some("no") => Some(Side::Sell),
                        _ => None,
                    };
                    let yes_settlement_value = match leg
                        .get("yes_settlement_value_dollars")
                        .filter(|v| !v.is_null())
                    {
                        Some(v) => Some(parse_q_value(
                            ORIGIN,
                            channel,
                            "rfq.leg.yes_settlement_value_dollars",
                            v,
                        )?),
                        None => None,
                    };
                    legs.push(RfqLegSelection {
                        event_id: ev,
                        market_id: mk.to_owned(),
                        listing: Some(listing(mk)),
                        side: leg_side,
                        yes_settlement_value,
                    });
                }
            }
            Ok(vec![Event::RfqSignal {
                origin: ORIGIN.to_owned(),
                listing: listing(ticker),
                rfq_id: rfq_id.to_owned(),
                action,
                side,
                qty,
                price: yes_bid.clone(),
                details: Some(Box::new(RfqDetails {
                    quote_id: m
                        .get("quote_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned),
                    batch_id: m
                        .get("rfq_batch_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned),
                    collection_id: m
                        .get("mve_collection_ticker")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned),
                    allowed_leg_misses,
                    legs,
                    target_cost,
                    target_cost_excludes_fees: m
                        .get("target_cost_excludes_fees")
                        .and_then(Value::as_bool),
                    yes_bid,
                    yes_qty,
                    no_bid,
                    no_qty,
                    order_id: m
                        .get("order_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned),
                    client_order_id: m
                        .get("client_order_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(ToOwned::to_owned),
                    ..RfqDetails::default()
                })),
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
            Ok(vec![Event::AccountLifecycle {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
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
        "error" => {
            // Kalshi WS error code 25 ("Subscription buffer overflow") is a documented server-side
            // connection continuity drop (immediately followed by `unsubscribed`); intake retires
            // all L2 books owned by `stream_id` until fresh snapshots arrive rather than raising a
            // spurious codec decode error or a synthetic venue-wide halt. All other WS error codes
            // fail closed as decode errors.
            if val
                .get("msg")
                .and_then(|m| m.get("code"))
                .and_then(Value::as_i64)
                == Some(25)
            {
                Ok(Vec::new())
            } else {
                Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("Kalshi WS error frame: {val}"),
                ))
            }
        }
        other => Err(DecodeError::new(
            ORIGIN,
            channel,
            format!("unhandled Kalshi WS type {other:?}"),
        )),
    }
}

fn inline_param(scope: &[u8], key: &[u8], code: &[u8], text: &str) -> Param {
    Param {
        quantity: Quantity::of(Scoped::of(scope, key)),
        value: ParamValue::Inline {
            source: Source::of(Scoped::of(scope, code)),
            text: Text::from_bytes(text.as_bytes()),
        },
    }
}

fn decode_mve_collections(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val
        .get("multivariate_contracts")
        .and_then(Value::as_array)
    else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing multivariate_contracts array",
        ));
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items {
        let Some(ticker) = item.get("collection_ticker").and_then(Value::as_str) else {
            continue;
        };
        if ticker.is_empty() {
            continue;
        }
        let mut params = Vec::new();
        if let Some(alm) = item.get("allowed_leg_misses").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "allowed_leg_misses", alm)?;
            params.push(term_param(
                b"allowed_leg_misses",
                ParamValue::Scalar { value: q },
            ));
        }
        if let Some(title) = item.get("title").and_then(Value::as_str) {
            if !title.is_empty() {
                params.push(inline_param(
                    b"kalshi mve_collection",
                    b"title",
                    ticker.as_bytes(),
                    title,
                ));
            }
        }
        if let Some(desc) = item.get("description").and_then(Value::as_str) {
            if !desc.is_empty() {
                params.push(inline_param(
                    b"kalshi mve_collection",
                    b"description",
                    ticker.as_bytes(),
                    desc,
                ));
            }
        }
        if let Some(func) = item.get("functional_description").and_then(Value::as_str) {
            if !func.is_empty() {
                params.push(inline_param(
                    b"kalshi mve_collection",
                    b"functional_description",
                    ticker.as_bytes(),
                    func,
                ));
            }
        }
        let mut seen_assoc_events = std::collections::BTreeSet::new();
        if let Some(assoc_objs) = item.get("associated_events").and_then(Value::as_array) {
            for ev_obj in assoc_objs {
                let Some(ev_t) = ev_obj
                    .get("ticker")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                else {
                    continue;
                };
                if seen_assoc_events.insert(ev_t.to_owned()) {
                    params.push(term_param(
                        b"associated_event",
                        ParamValue::Agreement {
                            agreement: Agreement::of(Scoped::of(b"kalshi event", ev_t.as_bytes())),
                        },
                    ));
                }
                if let Some(yes_only) = ev_obj.get("is_yes_only").and_then(Value::as_bool) {
                    let k = format!("associated_event:{ev_t}:is_yes_only");
                    params.push(term_param(k.as_bytes(), ParamValue::Flag { value: yes_only }));
                }
                if let Some(sz_max) = ev_obj.get("size_max").filter(|v| !v.is_null()) {
                    let q = parse_q_value(ORIGIN, channel, "associated_event.size_max", sz_max)?;
                    let k = format!("associated_event:{ev_t}:size_max");
                    params.push(term_param(k.as_bytes(), ParamValue::Scalar { value: q }));
                }
                if let Some(sz_min) = ev_obj.get("size_min").filter(|v| !v.is_null()) {
                    let q = parse_q_value(ORIGIN, channel, "associated_event.size_min", sz_min)?;
                    let k = format!("associated_event:{ev_t}:size_min");
                    params.push(term_param(k.as_bytes(), ParamValue::Scalar { value: q }));
                }
            }
        }
        if let Some(assoc) = item.get("associated_event_tickers").and_then(Value::as_array) {
            for ev_t in assoc.iter().filter_map(Value::as_str) {
                if !ev_t.is_empty() && seen_assoc_events.insert(ev_t.to_owned()) {
                    params.push(term_param(
                        b"associated_event",
                        ParamValue::Agreement {
                            agreement: Agreement::of(Scoped::of(b"kalshi event", ev_t.as_bytes())),
                        },
                    ));
                }
            }
        }
        if let Some(is_all_yes) = item.get("is_all_yes").and_then(Value::as_bool) {
            params.push(term_param(
                b"is_all_yes",
                ParamValue::Flag { value: is_all_yes },
            ));
        }
        if let Some(is_ord) = item.get("is_ordered").and_then(Value::as_bool) {
            params.push(term_param(
                b"is_ordered",
                ParamValue::Flag { value: is_ord },
            ));
        }
        if let Some(is_single) = item
            .get("is_single_market_per_event")
            .and_then(Value::as_bool)
        {
            params.push(term_param(
                b"is_single_market_per_event",
                ParamValue::Flag { value: is_single },
            ));
        }
        if let Some(is_unord) = item.get("is_unordered").and_then(Value::as_bool) {
            params.push(term_param(
                b"is_unordered",
                ParamValue::Flag { value: is_unord },
            ));
        }
        if let Some(sz_min) = item.get("size_min").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "size_min", sz_min)?;
            params.push(term_param(b"size_min", ParamValue::Scalar { value: q }));
        }
        if let Some(sz_max) = item.get("size_max").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "size_max", sz_max)?;
            params.push(term_param(b"size_max", ParamValue::Scalar { value: q }));
        }
        if let Some(st) = item.get("series_ticker").and_then(Value::as_str) {
            if !st.is_empty() {
                params.push(term_param(
                    b"series",
                    ParamValue::Agreement {
                        agreement: Agreement::of(Scoped::of(b"kalshi series", st.as_bytes())),
                    },
                ));
            }
        }
        if let Some(open_s) = item.get("open_date").and_then(Value::as_str) {
            if let Some(inst) = parse_rfc3339(ORIGIN, open_s) {
                params.push(term_param(
                    b"open time",
                    ParamValue::Instant { value: inst },
                ));
            }
        }
        if let Some(close_s) = item.get("close_date").and_then(Value::as_str) {
            if let Some(inst) = parse_rfc3339(ORIGIN, close_s) {
                params.push(term_param(
                    b"close time",
                    ParamValue::Instant { value: inst },
                ));
            }
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi mve_collection", ticker.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_series_fee_changes(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val.get("series_fee_change_arr").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing series_fee_change_arr",
        ));
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items {
        let Some(id) = item.get("id").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        if let Some(st) = item.get("series_ticker").and_then(Value::as_str) {
            params.push(term_param(
                b"series",
                ParamValue::Agreement {
                    agreement: Agreement::of(Scoped::of(b"kalshi series", st.as_bytes())),
                },
            ));
        }
        if let Some(ft) = item.get("fee_type").and_then(Value::as_str) {
            params.push(term_param(
                b"fee_type",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                },
            ));
        }
        if let Some(fm) = item.get("fee_multiplier").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "fee_multiplier", fm)?;
            params.push(term_param(
                b"fee_multiplier",
                ParamValue::Scalar { value: q },
            ));
        }
        if let Some(ts) = item.get("scheduled_ts").and_then(Value::as_str) {
            let inst = parse_rfc3339(ORIGIN, ts).ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, format!("invalid scheduled_ts {ts:?}"))
            })?;
            params.push(term_param(
                b"scheduled_ts",
                ParamValue::Instant { value: inst },
            ));
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi series_fee_change", id.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_event_fee_changes(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val.get("event_fee_changes").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing event_fee_changes",
        ));
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items {
        let Some(id) = item.get("id").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        if let Some(et) = item.get("event_ticker").and_then(Value::as_str) {
            params.push(term_param(
                b"event",
                ParamValue::Agreement {
                    agreement: Agreement::of(Scoped::of(b"kalshi event", et.as_bytes())),
                },
            ));
        }
        if let Some(ft) = item.get("fee_type").and_then(Value::as_str) {
            params.push(term_param(
                b"fee_type",
                ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"kalshi fee_type", ft.as_bytes())),
                },
            ));
        }
        if let Some(fm) = item.get("fee_multiplier").filter(|v| !v.is_null()) {
            let q = parse_q_value(ORIGIN, channel, "fee_multiplier", fm)?;
            params.push(term_param(
                b"fee_multiplier",
                ParamValue::Scalar { value: q },
            ));
        }
        if let Some(ts) = item.get("scheduled_ts").and_then(Value::as_str) {
            let inst = parse_rfc3339(ORIGIN, ts).ok_or_else(|| {
                DecodeError::new(ORIGIN, channel, format!("invalid scheduled_ts {ts:?}"))
            })?;
            params.push(term_param(
                b"scheduled_ts",
                ParamValue::Instant { value: inst },
            ));
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi event_fee_change", id.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_milestones(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val.get("milestones").and_then(Value::as_array) else {
        return Err(DecodeError::new(ORIGIN, channel, "missing milestones array"));
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items {
        let Some(id) = item.get("id").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        for key in ["type", "category", "title", "notification_message"] {
            if let Some(s) = item.get(key).and_then(Value::as_str) {
                if !s.is_empty() {
                    params.push(inline_param(
                        b"kalshi milestone",
                        key.as_bytes(),
                        id.as_bytes(),
                        s,
                    ));
                }
            }
        }
        for arr_key in ["primary_event_tickers", "related_event_tickers"] {
            if let Some(arr) = item.get(arr_key).and_then(Value::as_array) {
                for ev_t in arr.iter().filter_map(Value::as_str) {
                    if !ev_t.is_empty() {
                        params.push(term_param(
                            arr_key.as_bytes(),
                            ParamValue::Agreement {
                                agreement: Agreement::of(Scoped::of(
                                    b"kalshi event",
                                    ev_t.as_bytes(),
                                )),
                            },
                        ));
                    }
                }
            }
        }
        for ts_key in ["start_date", "end_date"] {
            if let Some(ts) = item.get(ts_key).and_then(Value::as_str) {
                if !ts.is_empty() {
                    if let Some(inst) = parse_rfc3339(ORIGIN, ts) {
                        params.push(term_param(
                            ts_key.as_bytes(),
                            ParamValue::Instant { value: inst },
                        ));
                    }
                }
            }
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi milestone", id.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_structured_targets(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val.get("structured_targets").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing structured_targets array",
        ));
    };
    let mut events = Vec::with_capacity(items.len());
    for item in items {
        let Some(id) = item.get("id").and_then(Value::as_str) else {
            continue;
        };
        let mut params = Vec::new();
        for key in ["name", "type"] {
            if let Some(s) = item.get(key).and_then(Value::as_str) {
                if !s.is_empty() {
                    params.push(inline_param(
                        b"kalshi structured_target",
                        key.as_bytes(),
                        id.as_bytes(),
                        s,
                    ));
                }
            }
        }
        if let Some(details) = item.get("details") {
            if !details.is_null() {
                let raw = details.to_string();
                params.push(inline_param(
                    b"kalshi structured_target",
                    b"details_json",
                    id.as_bytes(),
                    &raw,
                ));
            }
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(b"kalshi structured_target", id.as_bytes())),
            params,
        });
    }
    Ok(events)
}

fn decode_live_data_batch(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let items = match val.get("live_datas") {
        Some(Value::Array(arr)) => arr,
        Some(Value::Null) | None => return Ok(Vec::new()),
        Some(_) => {
            return Err(DecodeError::new(
                ORIGIN,
                channel,
                "live_datas must be array or null",
            ))
        }
    };
    let mut events = Vec::new();
    let party = Party::of(Scoped::of(b"venue", b"kalshi"));
    for item in items {
        let Some(mid) = item.get("milestone_id").and_then(Value::as_str) else {
            continue;
        };
        if let Some(details) = item.get("details").and_then(Value::as_object) {
            for (k, v) in details {
                if let Ok(q) = parse_q_value(ORIGIN, channel, k, v) {
                    let qname = format!("{mid}:{k}");
                    events.push(Event::StreamTick {
                        party: party.clone(),
                        quantity: Quantity::of(Scoped::of(b"kalshi live_data", qname.as_bytes())),
                        stream_label: k.clone(),
                        value: q,
                        unit: pure_unit(),
                        valid_at: None,
                    });
                }
            }
        }
    }
    Ok(events)
}

fn decode_live_data_game_stats(
    channel: &str,
    channel_milestone: Option<&str>,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(root) = val.as_object() else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "game_stats payload must be a JSON object",
        ));
    };
    let Some(pbp) = root.get("pbp") else {
        // Per archived Kalshi OpenAPI GetGameStatsResponse: empty `{}` with `pbp` omitted means no
        // play-by-play is available for this milestone.
        return Ok(Vec::new());
    };
    if pbp.is_null() {
        return Ok(Vec::new());
    }
    let Some(pbp_obj) = pbp.as_object() else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "game_stats pbp must be a JSON object",
        ));
    };
    let Some(periods_val) = pbp_obj.get("periods") else {
        // Observed in 2,176 real Kalshi replies: `{"pbp":{}}` when no periods exist yet.
        if pbp_obj.is_empty() {
            return Ok(Vec::new());
        }
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "game_stats non-empty pbp missing periods array",
        ));
    };
    if periods_val.is_null() {
        return Ok(Vec::new());
    }
    let Some(periods) = periods_val.as_array() else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "game_stats pbp periods must be an array",
        ));
    };
    let mut milestone_prefix = "unscoped";
    if let Some(mid) = channel_milestone.or_else(|| {
        root.get("milestone_id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
    }) {
        milestone_prefix = mid;
    }
    let party = Party::of(Scoped::of(b"venue", b"kalshi"));
    let mut events = Vec::new();
    let emit_numeric_fields = |events: &mut Vec<Event>,
                               scope_prefix: &str,
                               label: &str,
                               obj: &serde_json::Map<String, Value>,
                               valid_at: Option<exact::instant::UtcInstant>,
                               wall_clock_first_seen: Option<u64>| {
        for (k, v) in obj {
            // Preserve `sequence` explicitly as its own numeric fact; handle `wall_clock`
            // explicitly via `valid_at` (event time) vs `wall_clock_first_seen` (observation time).
            if k == "wall_clock" {
                continue;
            }
            if !v.is_number() {
                continue;
            }
            if let Ok(q) = parse_q_value(ORIGIN, channel, k, v) {
                let qname = format!("{scope_prefix}:{k}");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"kalshi game_stats", qname.as_bytes())),
                    stream_label: label.to_owned(),
                    value: q,
                    unit: pure_unit(),
                    valid_at: valid_at.clone(),
                });
            }
        }
        if let Some(secs) = wall_clock_first_seen {
            let qname = format!("{scope_prefix}:wall_clock_first_seen");
            events.push(Event::StreamTick {
                party: party.clone(),
                quantity: Quantity::of(Scoped::of(b"kalshi game_stats", qname.as_bytes())),
                stream_label: label.to_owned(),
                value: Q::from_u64(secs),
                unit: pure_unit(),
                valid_at: None,
            });
        }
    };
    let extract_wall_clock =
        |obj: &serde_json::Map<String, Value>| -> (Option<exact::instant::UtcInstant>, Option<u64>, Option<String>) {
        let source = obj
            .get("wall_clock_source")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(ToOwned::to_owned);
        let secs = obj.get("wall_clock").and_then(Value::as_u64);
        match (source.as_deref(), secs) {
            // Keep `wall_clock_source == "first_seen"` strictly separate from event time (`valid_at`).
            (Some("first_seen"), Some(s)) => (None, Some(s), source),
            (_, Some(s)) => {
                let valid = s.checked_mul(1_000_000_000).map(view::terms::utc_from_wall_ns);
                (valid, None, source)
            }
            (_, None) => (None, None, source),
        }
    };

    for (p_idx, period) in periods.iter().enumerate() {
        let Some(pobj) = period.as_object() else {
            continue;
        };
        // Disambiguate periods carrying identical `period_number` (e.g., baseball top vs bottom
        // of the 10th inning) by combining period_type, period_name, period_number, and index.
        let mut p_parts: Vec<String> = Vec::new();
        if let Some(pt) = pobj
            .get("period_type")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            p_parts.push(pt.to_owned());
        }
        if let Some(pn) = pobj
            .get("period_name")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            p_parts.push(pn.to_owned());
        }
        if let Some(n) = pobj.get("period_number").and_then(Value::as_u64) {
            p_parts.push(format!("p{n}"));
        }
        let period_tag = if p_parts.is_empty() {
            format!("p{p_idx}")
        } else {
            format!("{}#{}", p_parts.join("/"), p_idx)
        };
        let Some(ev_list) = pobj.get("events").and_then(Value::as_array) else {
            continue;
        };
        for (e_idx, ev) in ev_list.iter().enumerate() {
            let Some(eobj) = ev.as_object() else {
                continue;
            };
            // Always retain receipt-local ordinal (`e{e_idx}`) even when an external `id` is
            // present so duplicated IDs inside one receipt never alias onto the same coordinate.
            let ev_scope = match eobj
                .get("id")
                .or_else(|| eobj.get("event_id"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                Some(id) => format!("{milestone_prefix}:{period_tag}:e{e_idx}:{id}"),
                None => format!("{milestone_prefix}:{period_tag}:e{e_idx}"),
            };
            let mut ev_label = "event".to_owned();
            if let Some(ty) = eobj
                .get("event_type")
                .or_else(|| eobj.get("type"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                ev_label = match eobj
                    .get("clock")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    Some(clk) => format!("{ty}@{clk}"),
                    None => ty.to_owned(),
                };
            }
            let (ev_valid, ev_first_seen, ev_wcs) = extract_wall_clock(eobj);
            if let Some(src) = ev_wcs {
                ev_label = format!("{ev_label}|wcs={src}");
            }
            let before_ev = events.len();
            emit_numeric_fields(
                &mut events,
                &ev_scope,
                &ev_label,
                eobj,
                ev_valid.clone(),
                ev_first_seen,
            );
            // Preserve authoritative non-numeric play-by-play events (e.g., basketball free_throw_in
            // carrying id + event_type + clock with no raw numeric score fields) rather than dropping.
            if events.len() == before_ev && eobj.get("plays").is_none() {
                let qname = format!("{ev_scope}:event");
                events.push(Event::StreamTick {
                    party: party.clone(),
                    quantity: Quantity::of(Scoped::of(b"kalshi game_stats", qname.as_bytes())),
                    stream_label: ev_label.clone(),
                    value: Q::one(),
                    unit: pure_unit(),
                    valid_at: ev_valid,
                });
            }

            if let Some(plays) = eobj.get("plays").and_then(Value::as_array) {
                for (pl_idx, play) in plays.iter().enumerate() {
                    let Some(plobj) = play.as_object() else {
                        continue;
                    };
                    // Always retain receipt-local ordinal (`pl{pl_idx}`) alongside any `play_id`
                    // so repeated `play_id` entries inside one receipt (e.g., sequence 52 vs 50
                    // with different home_points) never collide.
                    let pl_scope = match plobj
                        .get("play_id")
                        .or_else(|| plobj.get("id"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                    {
                        Some(id) => format!("{ev_scope}:pl{pl_idx}:{id}"),
                        None => format!("{ev_scope}:pl{pl_idx}"),
                    };
                    let mut pl_label = "play".to_owned();
                    if let Some(ty) = plobj
                        .get("play_type")
                        .or_else(|| plobj.get("type"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                    {
                        pl_label = match plobj
                            .get("clock")
                            .and_then(Value::as_str)
                            .filter(|s| !s.is_empty())
                        {
                            Some(clk) => format!("{ty}@{clk}"),
                            None => ty.to_owned(),
                        };
                    }
                    let (pl_valid, pl_first_seen, pl_wcs) = extract_wall_clock(plobj);
                    if let Some(src) = pl_wcs {
                        pl_label = format!("{pl_label}|wcs={src}");
                    }
                    let before_pl = events.len();
                    emit_numeric_fields(
                        &mut events,
                        &pl_scope,
                        &pl_label,
                        plobj,
                        pl_valid.clone(),
                        pl_first_seen,
                    );
                    if events.len() == before_pl {
                        let qname = format!("{pl_scope}:event");
                        events.push(Event::StreamTick {
                            party: party.clone(),
                            quantity: Quantity::of(Scoped::of(
                                b"kalshi game_stats",
                                qname.as_bytes(),
                            )),
                            stream_label: pl_label,
                            value: Q::one(),
                            unit: pure_unit(),
                            valid_at: pl_valid,
                        });
                    }
                }
            }
        }
    }
    Ok(events)
}

fn decode_weather_index(
    channel: &str,
    city: &str,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(series) = val.get("timeseries").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "weather index missing timeseries array",
        ));
    };
    let label = match val.get("config_version").and_then(Value::as_str) {
        Some(cv) if !cv.is_empty() => cv.to_owned(),
        Some(_) | None => city.to_owned(),
    };
    let party = Party::of(Scoped::of(b"venue", b"kalshi"));
    let quantity = Quantity::of(Scoped::of(b"kalshi weather_index", city.as_bytes()));
    let mut events = Vec::with_capacity(series.len());
    for pt in series {
        let Some(v_raw) = pt.get("v").filter(|v| !v.is_null()) else {
            continue;
        };
        let value = parse_q_value(ORIGIN, channel, "v", v_raw)?;
        let valid_at = pt
            .get("t")
            .and_then(Value::as_i64)
            .map(|ms| unix_millis_instant("kalshi", ms));
        events.push(Event::StreamTick {
            party: party.clone(),
            quantity: quantity.clone(),
            stream_label: label.clone(),
            value,
            unit: pure_unit(),
            valid_at,
        });
    }
    Ok(events)
}

fn decode_incentive_schedules(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(items) = val.get("schedules").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "missing schedules array",
        ));
    };
    let mut events = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let key_str = match (
            item.get("event_ticker").and_then(Value::as_str),
            item.get("series_ticker").and_then(Value::as_str),
        ) {
            (Some(ev), _) if !ev.is_empty() => format!("{ev}:{idx}"),
            (_, Some(sr)) if !sr.is_empty() => format!("{sr}:{idx}"),
            _ => format!("schedule:{idx}"),
        };
        let mut params = Vec::new();
        if let Some(ev) = item.get("event_ticker").and_then(Value::as_str) {
            if !ev.is_empty() {
                params.push(term_param(
                    b"event",
                    ParamValue::Agreement {
                        agreement: Agreement::of(Scoped::of(b"kalshi event", ev.as_bytes())),
                    },
                ));
            }
        }
        for num_key in ["reward", "discount_factor_bps", "target_size_fp", "window_days"] {
            if let Some(v) = item.get(num_key).filter(|v| !v.is_null()) {
                let q = parse_q_value(ORIGIN, channel, num_key, v)?;
                params.push(term_param(
                    num_key.as_bytes(),
                    ParamValue::Scalar { value: q },
                ));
            }
        }
        if let Some(ends) = item.get("ends").and_then(Value::as_str) {
            if !ends.is_empty() {
                let inst = parse_rfc3339(ORIGIN, ends).ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, format!("invalid ends {ends:?}"))
                })?;
                params.push(term_param(b"ends", ParamValue::Instant { value: inst }));
            }
        }
        events.push(Event::AgreementTerms {
            agreement: Agreement::of(Scoped::of(
                b"kalshi incentive_schedule",
                key_str.as_bytes(),
            )),
            params,
        });
    }
    Ok(events)
}

fn decode_dlp_programs(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    if !val.is_object() {
        return Err(DecodeError::new(
            ORIGIN,
            channel,
            "dlp_programs payload must be a JSON object",
        ));
    }
    let mut events = Vec::new();
    if let Some(arr) = val.get("incentivized_series").and_then(Value::as_array) {
        for (idx, item) in arr.iter().enumerate() {
            let code = match item.get("series_ticker").and_then(Value::as_str) {
                Some(s) if !s.is_empty() => s.to_owned(),
                _ => format!("dlp:{idx}"),
            };
            let raw = item.to_string();
            events.push(Event::AgreementTerms {
                agreement: Agreement::of(Scoped::of(b"kalshi dlp_program", code.as_bytes())),
                params: vec![inline_param(
                    b"kalshi dlp_program",
                    b"program_json",
                    code.as_bytes(),
                    &raw,
                )],
            });
        }
    }
    Ok(events)
}

fn margin_listing(ticker: &str) -> Agreement {
    Agreement::of(Scoped::of(b"kalshi-margin market", ticker.as_bytes()))
}

fn margin_source(code: &str) -> Source {
    Source::of(Scoped::of(b"kalshi-margin source", code.as_bytes()))
}

fn decode_margin_markets(
    channel: &str,
    stream_id: u64,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let Some(markets) = val.get("markets").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            "kalshi-margin",
            channel,
            "missing markets array",
        ));
    };
    let mut events = Vec::new();
    let party = Party::of(Scoped::of(b"venue", b"kalshi-margin"));
    for m in markets {
        let Some(ticker) = m.get("ticker").and_then(Value::as_str) else {
            continue;
        };
        if ticker.is_empty() {
            continue;
        }
        let mut params = Vec::new();
        for num_key in [
            "contract_size",
            "tick_size",
            "minimum_quantity",
            "underlying_multiplier",
            "reporting_contract_size",
            "funding_cap",
            "funding_deadband",
            "exchange_index",
            "market_version",
        ] {
            if let Some(v) = m.get(num_key).filter(|v| !v.is_null()) {
                let q = parse_q_value("kalshi-margin", channel, num_key, v)?;
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", num_key.as_bytes())),
                    value: ParamValue::Scalar { value: q },
                });
            }
        }
        if let Some(frac) = m.get("fractional_trading_enabled").and_then(Value::as_bool) {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", b"fractional_trading_enabled")),
                value: ParamValue::Flag { value: frac },
            });
        }
        for txt_key in [
            "title",
            "asset_class",
            "underlying_ticker",
            "market_id",
            "funding_limit_unit",
            "funding_invalid_premium_handling",
        ] {
            if let Some(s) = m.get(txt_key).and_then(Value::as_str) {
                if !s.is_empty() {
                    params.push(inline_param(
                        b"kalshi-margin market",
                        txt_key.as_bytes(),
                        ticker.as_bytes(),
                        s,
                    ));
                }
            }
        }
        events.push(Event::ListingDeclared {
            listing: margin_listing(ticker),
            constituting_source: margin_source(ticker),
            params,
            legs: Vec::new(),
        });

        let mut bids = Vec::new();
        let mut asks = Vec::new();
        if let (Some(bpx), Some(bsz)) = (
            m.get("bid").filter(|v| !v.is_null()),
            m.get("bid_size_fp").filter(|v| !v.is_null()),
        ) {
            let price = parse_q_value("kalshi-margin", channel, "bid", bpx)?;
            let qty = parse_q_value("kalshi-margin", channel, "bid_size_fp", bsz)?;
            if qty.is_positive() {
                bids.push(BookLevel { price, qty });
            }
        }
        if let (Some(apx), Some(asz)) = (
            m.get("ask").filter(|v| !v.is_null()),
            m.get("ask_size_fp").filter(|v| !v.is_null()),
        ) {
            let price = parse_q_value("kalshi-margin", channel, "ask", apx)?;
            let qty = parse_q_value("kalshi-margin", channel, "ask_size_fp", asz)?;
            if qty.is_positive() {
                asks.push(BookLevel { price, qty });
            }
        }
        if !bids.is_empty() || !asks.is_empty() {
            events.push(Event::BookSnapshot {
                origin: "kalshi-margin".to_owned(),
                stream_id,
                listing: margin_listing(ticker),
                extent: BookExtent::Top,
                bids,
                asks,
                sequence: None,
            });
        }
        for (field, label) in [
            ("reference_price", "reference_mark"),
            ("settlement_mark_price", "settlement_mark"),
            ("liquidation_mark_price", "liquidation_mark"),
        ] {
            if let Some(obj) = m.get(field).and_then(Value::as_object) {
                if let Some(pv) = obj.get("price").filter(|v| !v.is_null()) {
                    let px = parse_q_value("kalshi-margin", channel, field, pv)?;
                    let valid_at = obj
                        .get("ts_ms")
                        .and_then(Value::as_i64)
                        .map(|ms| unix_millis_instant("kalshi-margin", ms));
                    let qname = format!("{ticker}:{label}");
                    events.push(Event::StreamTick {
                        party: party.clone(),
                        quantity: Quantity::of(Scoped::of(b"kalshi-margin mark", qname.as_bytes())),
                        stream_label: label.to_owned(),
                        value: px,
                        unit: usd_per_contract(),
                        valid_at,
                    });
                }
            }
        }
    }
    Ok(events)
}

fn decode_margin_risk_parameters(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(map) = val
        .get("initial_margin_multiplier")
        .and_then(Value::as_object)
    else {
        return Err(DecodeError::new(
            "kalshi-margin",
            channel,
            "missing initial_margin_multiplier map",
        ));
    };
    let mut events = Vec::with_capacity(map.len());
    for (ticker, mult_val) in map {
        if mult_val.is_null() {
            continue;
        }
        let mult = parse_q_value("kalshi-margin", channel, "initial_margin_multiplier", mult_val)?;
        events.push(Event::AgreementTerms {
            agreement: margin_listing(ticker),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"initial_margin_multiplier")),
                value: ParamValue::Scalar { value: mult },
            }],
        });
    }
    Ok(events)
}

fn decode_margin_corporate_actions(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(actions) = val.get("corporate_actions").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            "kalshi-margin",
            channel,
            "missing corporate_actions array",
        ));
    };
    let mut events = Vec::with_capacity(actions.len());
    for act in actions {
        let Some(ticker) = act
            .get("market_ticker")
            .or_else(|| act.get("ticker"))
            .and_then(Value::as_str)
        else {
            continue;
        };
        let detail = match act.get("action_type").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => "corporate_action".to_owned(),
        };
        let effective_at = act
            .get("effective_ts")
            .and_then(Value::as_str)
            .and_then(|ts| parse_rfc3339("kalshi-margin", ts));
        events.push(Event::LifecycleSignal {
            origin: "kalshi-margin".to_owned(),
            target: margin_listing(ticker),
            kind: LifecycleKind::CorporateAction,
            detail,
            effective_at,
        });
    }
    Ok(events)
}

fn decode_margin_exchange_status(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let trading_active = val
        .get("trading_active")
        .and_then(Value::as_bool)
        .ok_or_else(|| {
            DecodeError::new("kalshi-margin", channel, "missing trading_active boolean")
        })?;
    let exchange_active = val
        .get("exchange_active")
        .and_then(Value::as_bool)
        .ok_or_else(|| {
            DecodeError::new("kalshi-margin", channel, "missing exchange_active boolean")
        })?;
    Ok(vec![Event::Maintenance {
        origin: "kalshi-margin".to_owned(),
        active: !(trading_active && exchange_active),
    }])
}

fn decode_margin_funding_historical(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(rates) = val.get("funding_rates").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            "kalshi-margin",
            channel,
            "missing funding_rates array",
        ));
    };
    let party = Party::of(Scoped::of(b"venue", b"kalshi-margin"));
    let mut events = Vec::with_capacity(rates.len() * 2);
    for r in rates {
        let Some(ticker) = r.get("market_ticker").and_then(Value::as_str) else {
            continue;
        };
        let valid_at = match r.get("funding_time").and_then(Value::as_str) {
            Some(ts) => Some(parse_rfc3339("kalshi-margin", ts).ok_or_else(|| {
                DecodeError::new("kalshi-margin", channel, format!("invalid funding_time {ts:?}"))
            })?),
            None => None,
        };
        if let Some(fr) = r.get("funding_rate").filter(|v| !v.is_null()) {
            let value = parse_q_value("kalshi-margin", channel, "funding_rate", fr)?;
            let qname = format!("{ticker}:funding_rate");
            events.push(Event::StreamTick {
                party: party.clone(),
                quantity: Quantity::of(Scoped::of(b"kalshi-margin funding", qname.as_bytes())),
                stream_label: "funding_rate".to_owned(),
                value,
                unit: pure_unit(),
                valid_at: valid_at.clone(),
            });
        }
        if let Some(mp) = r.get("mark_price").filter(|v| !v.is_null()) {
            let value = parse_q_value("kalshi-margin", channel, "mark_price", mp)?;
            let qname = format!("{ticker}:settlement_mark");
            events.push(Event::StreamTick {
                party: party.clone(),
                quantity: Quantity::of(Scoped::of(b"kalshi-margin mark", qname.as_bytes())),
                stream_label: "settlement_mark".to_owned(),
                value,
                unit: usd_per_contract(),
                valid_at,
            });
        }
    }
    Ok(events)
}

fn decode_margin_trades(channel: &str, val: &Value) -> Result<Vec<Event>, DecodeError> {
    let Some(trades) = val.get("trades").and_then(Value::as_array) else {
        return Err(DecodeError::new(
            "kalshi-margin",
            channel,
            "missing trades array",
        ));
    };
    let mut events = Vec::with_capacity(trades.len());
    for t in trades {
        let Some(ticker) = t.get("ticker").and_then(Value::as_str) else {
            continue;
        };
        let px = parse_q_value(
            "kalshi-margin",
            channel,
            "price",
            t.get("price")
                .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "trade missing price"))?,
        )?;
        let qty = parse_q_value(
            "kalshi-margin",
            channel,
            "count",
            t.get("count")
                .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "trade missing count"))?,
        )?;
        let side = match t.get("taker_side").and_then(Value::as_str) {
            Some("bid") => Some(Side::Buy),
            Some("ask") => Some(Side::Sell),
            None => None,
            Some(other) => {
                return Err(DecodeError::new(
                    "kalshi-margin",
                    channel,
                    format!("unexpected margin taker_side {other:?}"),
                ))
            }
        };
        let trade_id = match t.get("trade_id").and_then(Value::as_str) {
            Some(s) => s.to_owned(),
            None => String::new(),
        };
        let event_ts = t
            .get("created_time")
            .and_then(Value::as_str)
            .and_then(|s| parse_rfc3339("kalshi-margin", s));
        events.push(Event::TradePrint {
            origin: "kalshi-margin".to_owned(),
            listing: margin_listing(ticker),
            side,
            price: px,
            qty,
            trade_id,
            event_ts,
            sending_ts: None,
        });
    }
    Ok(events)
}

fn decode_margin_ws_json(
    channel: &str,
    _stream_id: u64,
    val: &Value,
) -> Result<Vec<Event>, DecodeError> {
    let ty = val
        .get("type")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "ws frame missing type"))?;
    let msg = val.get("msg");
    match ty {
        "subscribed" | "unsubscribed" | "ok" | "list_subscriptions" => Ok(Vec::new()),
        "exchange_status" => {
            let m = msg
                .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "missing msg"))?;
            decode_margin_exchange_status(channel, m)
        }
        "corporate_actions" => {
            let m = msg
                .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .or_else(|| m.get("ticker"))
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new("kalshi-margin", channel, "corporate_actions missing ticker")
                })?;
            let detail = match m.get("action_type").and_then(Value::as_str) {
                Some(s) => s.to_owned(),
                None => "corporate_action".to_owned(),
            };
            Ok(vec![Event::LifecycleSignal {
                origin: "kalshi-margin".to_owned(),
                target: margin_listing(ticker),
                kind: LifecycleKind::CorporateAction,
                detail,
                effective_at: None,
            }])
        }
        "market_lifecycle_v2" => {
            let m = msg
                .ok_or_else(|| DecodeError::new("kalshi-margin", channel, "missing msg"))?;
            let ticker = m
                .get("market_ticker")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new("kalshi-margin", channel, "lifecycle missing market_ticker")
                })?;
            let ev_type = m
                .get("event_type")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    DecodeError::new("kalshi-margin", channel, "lifecycle missing event_type")
                })?;
            let kind = match ev_type {
                "created" => LifecycleKind::Created,
                "activated" | "reopened" | "open" => LifecycleKind::Activated,
                "deactivated" | "halted" | "paused" => LifecycleKind::Halted,
                "resumed" => LifecycleKind::Resumed,
                "close_date_updated" | "closed" => LifecycleKind::Closed,
                "settled" | "determined" | "finalized" => LifecycleKind::Finalized,
                other => {
                    return Err(DecodeError::new(
                        "kalshi-margin",
                        channel,
                        format!("unexpected margin lifecycle event_type {other:?}"),
                    ))
                }
            };
            Ok(vec![Event::LifecycleSignal {
                origin: "kalshi-margin".to_owned(),
                target: margin_listing(ticker),
                kind,
                detail: ev_type.to_owned(),
                effective_at: None,
            }])
        }
        "error" => Err(DecodeError::new(
            "kalshi-margin",
            channel,
            format!("Kalshi Margin WS error frame: {val}"),
        )),
        other => Err(DecodeError::new(
            "kalshi-margin",
            channel,
            format!("unhandled Kalshi Margin WS type {other:?}"),
        )),
    }
}

#[cfg(test)]
mod live_data_and_overflow_tests {
    use super::*;

    /// Read a standalone payload as the checked-in declarations bind its channel.
    fn decode(
        channel: &str,
        account: &str,
        stream_id: u64,
        payload: &[u8],
    ) -> Result<Vec<Event>, DecodeError> {
        crate::declared_frame(ORIGIN, channel, account, stream_id, payload)
    }

    #[test]
    fn kalshi_ws_code_25_overflow_decodes_cleanly_while_other_errors_fail_closed() {
        let overflow = br#"{"type":"error","sid":1,"seq":5876027,"msg":{"code":25,"msg":"Subscription buffer overflow"},"sending_ts_ms":1797040874505}"#;
        let evs = decode("ws/v2", "", 7, overflow).expect("code 25 overflow decodes cleanly");
        assert!(evs.is_empty());

        let bad_sub = br#"{"type":"error","sid":1,"seq":2,"msg":{"code":6,"msg":"Already subscribed"}}"#;
        assert!(decode("ws/v2", "", 7, bad_sub).is_err());
    }

    #[test]
    fn decode_live_data_game_stats_extracts_pbp_events_and_nested_plays() {
        assert!(decode("rest/live_data_game_stats", "", 1, b"{}")
            .expect("empty object ok")
            .is_empty());
        // Real observed Kalshi shape (`2,176` of `32,766` replies): `{"pbp":{}}`
        assert!(decode("rest/live_data_game_stats", "", 1, br#"{"pbp":{}}"#)
            .expect("empty pbp object ok")
            .is_empty());

        let live_sample = br#"{"pbp":{"periods":[{"period_name":"OT4","period_number":8,"period_type":"overtime","events":[{"away_points":24,"def_points":0,"end_reason":"Conversion","gain":0,"home_points":22,"off_points":2,"play_count":1,"plays":[{"away_points":24,"clock":"","description":"TWO-POINT CONVERSION ATTEMPT.","down":0,"home_points":22,"play_id":"74358440-19b6-11ed-a27e-031346de53a8","play_type":"conversion","possession":"19775492-f1eb-4bc5-9e15-078ebd689c0f","sequence":1660250723866,"turnover":"","type":"football_play","wall_clock":1660250715,"yfd":0}],"possession":"19775492-f1eb-4bc5-9e15-078ebd689c0f","type":"football_drive"}]}]}}"#;
        let evs = decode(
            "rest/live_data_game_stats/29e76d73-ab63-4a85-a3da-d35050bfdc8f",
            "",
            1,
            live_sample,
        )
        .expect("decode live pbp game_stats");
        assert!(
            evs.iter().any(|ev| matches!(
                ev,
                Event::StreamTick { quantity, value, .. }
                    if quantity.id().code()
                        == b"29e76d73-ab63-4a85-a3da-d35050bfdc8f:overtime/OT4/p8#0:e0:away_points"
                    && *value == Q::from_u64(24)
            )),
            "must decode period event away_points=24"
        );
        assert!(
            evs.iter().any(|ev| matches!(
                ev,
                Event::StreamTick { quantity, value, valid_at, .. }
                    if quantity.id().code()
                        == b"29e76d73-ab63-4a85-a3da-d35050bfdc8f:overtime/OT4/p8#0:e0:pl0:74358440-19b6-11ed-a27e-031346de53a8:home_points"
                    && *value == Q::from_u64(22)
                    && valid_at.is_some()
            )),
            "must decode nested play home_points=22 with wall_clock valid_at"
        );
        assert!(
            evs.iter().any(|ev| matches!(
                ev,
                Event::StreamTick { quantity, value, .. }
                    if quantity.id().code()
                        == b"29e76d73-ab63-4a85-a3da-d35050bfdc8f:overtime/OT4/p8#0:e0:pl0:74358440-19b6-11ed-a27e-031346de53a8:sequence"
                    && *value == Q::from_u64(1660250723866)
            )),
            "must emit sequence explicitly as a separate numeric fact"
        );

        // Adversarial real-data control (`c6b1b07c`): repeated identical `play_id` inside the same
        // event with different `sequence`, `home_points`, `clock`, and `wall_clock_source=first_seen`.
        let dup_play_id = br#"{"pbp":{"periods":[{"period_name":"Q3","period_number":3,"period_type":"quarter","events":[{"plays":[{"play_id":"opticodds:d78b83afa4cec9fa","wall_clock":1793478034,"wall_clock_source":"first_seen","sequence":52,"home_points":41,"clock":"08:43","play_type":"shot"},{"play_id":"opticodds:other","sequence":51,"home_points":44},{"play_id":"opticodds:d78b83afa4cec9fa","wall_clock":1793478034,"wall_clock_source":"first_seen","sequence":50,"home_points":47,"play_type":"shot"}]}]}]}}"#;
        let dup_evs = decode(
            "rest/live_data_game_stats/c6b1b07c-8a9d-5e3b-ac1c-df137302e378",
            "",
            1,
            dup_play_id,
        )
        .expect("dup play_id decode");
        let mut seen_keys = std::collections::BTreeSet::new();
        for ev in &dup_evs {
            if let Event::StreamTick { quantity, .. } = ev {
                assert!(
                    seen_keys.insert(quantity.id().code().to_vec()),
                    "duplicate coordinate inside single game_stats receipt: {:?}",
                    std::str::from_utf8(quantity.id().code())
                );
            }
        }
        assert!(dup_evs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, valid_at, stream_label, .. }
                if quantity.id().code()
                    == b"c6b1b07c-8a9d-5e3b-ac1c-df137302e378:quarter/Q3/p3#0:e0:pl0:opticodds:d78b83afa4cec9fa:home_points"
                && *value == Q::from_u64(41)
                && valid_at.is_none()
                && stream_label == "shot@08:43|wcs=first_seen"
        )));
        assert!(dup_evs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, valid_at, stream_label, .. }
                if quantity.id().code()
                    == b"c6b1b07c-8a9d-5e3b-ac1c-df137302e378:quarter/Q3/p3#0:e0:pl2:opticodds:d78b83afa4cec9fa:home_points"
                && *value == Q::from_u64(47)
                && valid_at.is_none()
                && stream_label == "shot|wcs=first_seen"
        )));
        assert!(dup_evs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, valid_at, .. }
                if quantity.id().code()
                    == b"c6b1b07c-8a9d-5e3b-ac1c-df137302e378:quarter/Q3/p3#0:e0:pl0:opticodds:d78b83afa4cec9fa:wall_clock_first_seen"
                && *value == Q::from_u64(1793478034)
                && valid_at.is_none()
        )));
        assert!(dup_evs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, .. }
                if quantity.id().code()
                    == b"c6b1b07c-8a9d-5e3b-ac1c-df137302e378:quarter/Q3/p3#0:e0:pl0:opticodds:d78b83afa4cec9fa:sequence"
                && *value == Q::from_u64(52)
        )));
        assert!(dup_evs.iter().any(|ev| matches!(
            ev,
            Event::StreamTick { quantity, value, .. }
                if quantity.id().code()
                    == b"c6b1b07c-8a9d-5e3b-ac1c-df137302e378:quarter/Q3/p3#0:e0:pl2:opticodds:d78b83afa4cec9fa:sequence"
                && *value == Q::from_u64(50)
        )));

        // Baseball top/bottom same period_number MUST NOT collide!
        let baseball_same_inning = br#"{"pbp":{"periods":[{"period_name":"Bottom 10","period_number":10,"period_type":"bottom","events":[{"away_points":4,"home_points":5}]},{"period_name":"Top 10","period_number":10,"period_type":"top","events":[{"away_points":4,"home_points":3}]}]}}"#;
        let bb = decode("rest/live_data_game_stats/ab7605ac", "", 1, baseball_same_inning)
            .expect("baseball decode");
        let bb_keys: std::collections::BTreeSet<Vec<u8>> = bb
            .iter()
            .filter_map(|e| {
                if let Event::StreamTick { quantity, .. } = e {
                    Some(quantity.id().code().to_vec())
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(bb_keys.len(), 4, "top & bottom 10th must have 4 distinct coordinates");

        // Non-numeric basketball event (`id + event_type + clock`) MUST be preserved!
        let bball = br#"{"pbp":{"periods":[{"period_name":"Q4","period_number":4,"period_type":"quarter","events":[{"id":"1-79005231","event_type":"free_throw_in","clock":"0:43"}]}]}}"#;
        let bbevs = decode("rest/live_data_game_stats/8c7e3fb7", "", 1, bball).expect("bball ok");
        assert!(
            bbevs.iter().any(|ev| matches!(
                ev,
                Event::StreamTick { quantity, stream_label, .. }
                    if quantity.id().code() == b"8c7e3fb7:quarter/Q4/p4#0:e0:1-79005231:event"
                    && stream_label == "free_throw_in@0:43"
            )),
            "must preserve authoritative non-numeric basketball event"
        );

        assert!(decode("rest/live_data_game_stats", "", 1, b"[]").is_err());
    }
}
