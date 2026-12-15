//! Typed Coinbase Advanced Trade REST v3, v2 Transactions, and WebSocket decoders.
//!
//! Exact tie-out realized from `rows/evidence/fixtures/coinbase/account/usd_order_settlement.json`:
//! - USD v2 account transactions (`status == "completed"`) post `amount.amount`.
//! - Advanced Trade `fills` with `size_in_quote == true` post `-commission` once per fill in the
//!   product's quote asset (`keeperQuoteFeeOnce`) and convert quote `size` to base `size / price`.
//! - `accounts` attest `total_cash = available + hold`, `available`, and `hold` across all assets.
//! - The public market socket (`ws/advanced`, `ws/market`) is read by its declaration,
//!   `coinbase.market_ws` in `rows/sources/coinbase.json` ([`read_market`]).

use exact::name::{Agreement, Quantity, Scoped, Source};
use exact::num::{Sign, Q};
use exact::schema::{Param, ParamValue, Side};
use serde_json::Value;
use view::{Event, OrderIntent};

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

/// The messages a Coinbase channel carries, bound by declaration (`"coinbase.<name>"`,
/// [`crate::Codecs`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reader {
    Products,
    Fills,
    Orders,
    Transactions,
    TransactionSummary,
    /// The account's transaction summary for its US futures (product_type FUTURE at product_venue
    /// FCM): the futures fee tier, stated on the account's FCM sub-account.
    FcmTransactionSummary,
    FcmBalance,
    CfmPositions,
    CfmMarginWindow,
    CfmSweeps,
    WsUser,
}

impl Reader {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "products" => Self::Products,
            "fills" => Self::Fills,
            "orders" => Self::Orders,
            "transactions" => Self::Transactions,
            "transaction_summary" => Self::TransactionSummary,
            "fcm_transaction_summary" => Self::FcmTransactionSummary,
            "fcm_balance" => Self::FcmBalance,
            "cfm_positions" => Self::CfmPositions,
            "cfm_margin_window" => Self::CfmMarginWindow,
            "cfm_sweeps" => Self::CfmSweeps,
            "ws_user" => Self::WsUser,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Products => "products",
            Self::Fills => "fills",
            Self::Orders => "orders",
            Self::Transactions => "transactions",
            Self::TransactionSummary => "transaction_summary",
            Self::FcmTransactionSummary => "fcm_transaction_summary",
            Self::FcmBalance => "fcm_balance",
            Self::CfmPositions => "cfm_positions",
            Self::CfmMarginWindow => "cfm_margin_window",
            Self::CfmSweeps => "cfm_sweeps",
            Self::WsUser => "ws_user",
        }
    }
}

/// Decode one Coinbase payload as the message its declaration names.
pub(crate) fn read(reader: Reader, channel: &str, account: &str, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let val: Value = serde_json::from_slice(payload)
        .map_err(|err| DecodeError::new(ORIGIN, channel, format!("json: {err}")))?;
    match reader {
        Reader::Products => decode_products(channel, &val),
        Reader::Fills => decode_fills(channel, account, &val),
        Reader::Orders => decode_orders(channel, account, &val),
        Reader::Transactions => decode_transactions(channel, account, &val),
        Reader::TransactionSummary => decode_transaction_summary(channel, account, &val),
        Reader::FcmTransactionSummary => decode_transaction_summary(channel, &format!("{account}:fcm"), &val),
        Reader::FcmBalance => decode_fcm_balance(channel, account, &val),
        Reader::CfmPositions => decode_cfm_positions(channel, account, &val),
        Reader::CfmMarginWindow => decode_cfm_margin_window(channel, account, &val),
        Reader::CfmSweeps => decode_cfm_sweeps(channel, account, &val),
        Reader::WsUser => decode_ws_user(channel, account, &val),
    }
}

/// Whether a frame is one of Coinbase's public market sockets: an unsigned connection's received
/// text on `ws/advanced` or `ws/market`.
pub fn public_market(origin: &str, channel: &str, account: &str, kind: u16) -> bool {
    origin == ORIGIN && matches!(channel, "ws/market" | "ws/advanced") && account.is_empty() && kind == 1
}

/// Read one frame of Coinbase's public market socket by its declaration, `coinbase.market_ws`.
pub fn read_market(channel: &str, account: &str, stream_id: u64, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
    let frame = crate::message::Frame { origin: ORIGIN, channel, account, stream_id };
    crate::message::read(crate::message::Message::CoinbaseMarketWs, frame, payload).map(|stated| stated.events)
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

// The balance summary binds two distinct accounts to one margin report.
// Futures obligations can draw on spot cash. CFM balances cannot be
// added to the wallet available for spot trading.
fn margin_recourse(account: &str, futures: &str) -> Event {
    Event::AccountEvidence {
        origin: ORIGIN.into(),
        account: account.into(),
        asset: usd_asset(),
        fact: view::AccountFact::Recourse {
            origin: ORIGIN.into(),
            account: futures.into(),
            asset: usd_asset(),
        },
    }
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
            replace_scope: false,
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
    events.push(margin_recourse(account, &fcm_account));
    events.push(Event::AccountTerms {
        replace_scope: false,
        origin: ORIGIN.to_owned(),
        account: fcm_account.clone(),
        scope: fcm_scope,
        params,
    });
    // Per Coinbase OpenAPI (`GetFCMBalanceSummaryResponse`):
    // - `total_usd_balance` = CBI spot USD + CFM USD (combined!)
    // - `futures_buying_power` = cross-collateralized CBI USD + USDC + CFM USD
    // - `cfm_usd_balance` = strictly segregated CFTC futures USD NOT in spot wallets.
    // The futures account's cash is `cfm_usd_balance` alone (zero spot/FCM double-counting of
    // what it holds). What it may use is `futures_buying_power`, "the amount of your cash balance
    // that is available to trade CFM futures": the venue's own available figure for it, which
    // counts cash the spot units hold. The funding law keeps the two from being spent twice:
    // the units are one funding component, only one of them may hold an open order, and a
    // figure stated before a posting elsewhere in the component funds nothing until restated.
    let cfm_cash = match summary
        .get("cfm_usd_balance")
        .and_then(|v| v.get("value"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        Some(v) => Some(parse_q_value(ORIGIN, channel, "cfm_usd_balance", v)?),
        None => None,
    };
    let buying_power = match summary
        .get("futures_buying_power")
        .and_then(|v| v.get("value"))
        .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
    {
        Some(v) => Some(parse_q_value(ORIGIN, channel, "futures_buying_power", v)?),
        None => None,
    };
    if cfm_cash.is_some() {
        events.push(Event::BalanceAttested {
            origin: ORIGIN.to_owned(),
            account: fcm_account,
            asset: usd_asset(),
            total_cash: cfm_cash,
            available: buying_power,
            hold: None,
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        });
    }
    Ok(events)
}

fn push_product(channel: &str, events: &mut Vec<Event>, p: &Value) -> Result<(), DecodeError> {
    let pid = p
        .get("product_id")
        .and_then(Value::as_str)
        .ok_or_else(|| DecodeError::new(ORIGIN, channel, "product missing product_id"))?;
    declare_product(channel, events, p, pid)
}

fn declare_product(channel: &str, events: &mut Vec<Event>, p: &Value, pid: &str) -> Result<(), DecodeError> {
    let mut params = Vec::new();
    // A term like every other parameter of the listing, as the status socket's declaration
    // states it: a term's scope names it by its code.
    if let Some(ptype) = p.get("product_type").and_then(Value::as_str) {
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"product_type")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"coinbase product_type", ptype.as_bytes())),
            },
        });
    }
    for (field, stream_key) in [
        ("base_currency_id", "base_currency"),
        ("quote_currency_id", "quote_currency"),
    ] {
        if let Some(raw) = p.get(field) {
            let code = raw
                .as_str()
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, format!("non-string {field}")))?;
            // A derivative can explicitly declare no deliverable base. A
            // contract root unit is not a spot asset transfer.
            if !code.is_empty() {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", stream_key.as_bytes())),
                    value: ParamValue::Asset { asset: asset(code) },
                });
            }
        }
    }
    // The publisher names the unified book via alias. Keep this distinct
    // from parentage (no term inheritance) and from execution authority.
    if let Some(raw) = p.get("alias") {
        let alias = raw
            .as_str()
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "non-string product alias"))?;
        let book = if alias.is_empty() { pid } else { alias };
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"quantity", b"unified book")),
            value: ParamValue::Quantity {
                quantity: Quantity::of(Scoped::of(b"coinbase unified book", book.as_bytes())),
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
    // Size limits apply in different assets. A published zero (including
    // the futures quote minimum) is distinct from a missing bound.
    for field in [
        "base_min_size",
        "base_max_size",
        "quote_min_size",
        "quote_max_size",
        "min_market_funds",
    ] {
        if let Some(raw) = p
            .get(field)
            .filter(|v| !v.is_null() && v.as_str() != Some(""))
        {
            let value = parse_q_value(ORIGIN, channel, field, raw)?;
            if value.is_negative() {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    format!("negative {field}"),
                ));
            }
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", field.as_bytes())),
                value: ParamValue::Scalar { value },
            });
        }
    }
    for field in [
        "limit_only",
        "post_only",
        "cancel_only",
        "view_only",
        "is_disabled",
        "trading_disabled",
        "auction_mode",
    ] {
        let declared = p
            .get(field)
            .filter(|v| !v.is_null())
            .map(|raw| {
                raw.as_bool().ok_or_else(|| {
                    DecodeError::new(ORIGIN, channel, format!("non-boolean {field}"))
                })
            })
            .transpose()?;
        if let Some(value) = declared {
            params.push(Param {
                quantity: Quantity::of(Scoped::of(b"term", field.as_bytes())),
                value: ParamValue::Flag { value },
            });
        }
    }
    let session = p.get("fcm_trading_session_details");
    if let Some(close) = session
        .and_then(|s| s.get("close_time"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
    {
        let value = parse_rfc3339(ORIGIN, close)
            .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid session close_time"))?;
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"session_close")),
            value: ParamValue::Instant { value },
        });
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
        for (field, term_key, registry) in [
            ("contract_root_unit", b"contract_root_unit".as_slice(), b"coinbase contract_root_unit".as_slice()),
            ("contract_code", b"contract_code".as_slice(), b"coinbase contract_code".as_slice()),
            ("futures_asset_type", b"futures_asset_type".as_slice(), b"coinbase futures_asset_type".as_slice()),
        ] {
            if let Some(raw) = fpd.get(field).and_then(Value::as_str).filter(|s| !s.is_empty()) {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", term_key)),
                    value: ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(registry, raw.as_bytes())),
                    },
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
    let trading = p.get("trading_disabled").and_then(Value::as_bool);
    let open = session
        .and_then(|s| s.get("is_session_open"))
        .and_then(Value::as_bool);
    if trading.is_some() || open.is_some() {
        let halted = trading == Some(true) || open == Some(false);
        events.push(Event::LifecycleSignal {
            origin: ORIGIN.to_owned(),
            target: listing(pid),
            kind: if halted {
                view::LifecycleKind::Halted
            } else {
                view::LifecycleKind::Activated
            },
            detail: format!("trading_disabled={trading:?} is_session_open={open:?}"),
            effective_at: None,
        });
    }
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
        if let Some(total) = f
            .pointer("/commission_detail_total/total_commission")
            .filter(|value| !value.is_null() && value.as_str() != Some(""))
        {
            if parse_q_value(ORIGIN, channel, "total_commission", total)? != fee {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "inconsistent fill commission",
                ));
            }
        }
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
            // What the commission is a function of, for the fee formula and fold the declarations
            // name (coinbase.*_fee_account_tier at the account's stated tier rate,
            // coinbase.order_fee_fold per fill): the order, the fill's liquidity indicator, its
            // base quantity and price. A fill whose indicator names neither side
            // (UNKNOWN_LIQUIDITY_INDICATOR, or a value this reader does not know) states no
            // role; the indicator it wrote is kept in the inputs' context, and every role the
            // declarations admit is a candidate its stated commission decides among.
            let indicator = f.get("liquidity_indicator").and_then(Value::as_str);
            let role = match indicator {
                Some("TAKER") => Some(view::TermRole::Taker),
                Some("MAKER") => Some(view::TermRole::Maker),
                Some(_) | None => None,
            };
            let context = match (role, indicator) {
                (None, Some(stated)) => vec![("liquidity_indicator".to_owned(), stated.to_owned())],
                (Some(_), _) | (None, None) => Vec::new(),
            };
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: fill_account.clone(),
                asset: quote_asset.clone(),
                fact: view::AccountFact::OrderFeeInputs(Box::new(view::OrderFeeInputs {
                    occurrence_id: crate::accounting::identity(&[
                        ORIGIN,
                        &fill_account,
                        "fill",
                        trade_id,
                    ]),
                    record_id: trade_id.to_owned(),
                    posting_id: format!("cb_fee:{trade_id}"),
                    order_id: order_id.to_owned(),
                    listing: listing(product_id),
                    role,
                    context,
                    quantity: base_qty.clone(),
                    yes_price: price.clone(),
                    outlay_price: price.clone(),
                    cumulative_quantity: None,
                    cumulative_fee: None,
                    effective_at: effective_at.clone(),
                })),
            });
            events.push(Event::CashPosting {
                origin: ORIGIN.to_owned(),
                account: fill_account.clone(),
                asset: quote_asset.clone(),
                posting_id: format!("cb_fee:{trade_id}"),
                amount: fee.neg(),
                kind: "commission".to_owned(),
                effective_at: effective_at.clone(),
                order: None,
            });
        }
        // A delivered balance is held in the base wallet. Posting a second
        // long contract here would survive even a later wallet withdrawal.
        if f["product_type"] == "SPOT" {
            let (base, _) = product_id
                .rsplit_once('-')
                .filter(|(base, _)| !base.is_empty() && !is_cde_product(product_id))
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "invalid physical pair"))?;
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: fill_account.clone(),
                asset: quote_asset.clone(),
                fact: view::AccountFact::PhysicalFill {
                    trade_id: trade_id.to_owned(),
                    base: asset(base),
                    quote_sized: size_in_quote,
                },
            });
        } else {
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
        }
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
    let mut listings = Vec::new();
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
        let entry_price = match pos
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
        listings.push(listing(pid));
        events.push(Event::PositionAttested {
            origin: ORIGIN.to_owned(),
            account: format!("{account}:fcm"),
            asset: Some(usd_asset()),
            listing: listing(pid),
            qty,
            basis: view::PositionBasis { entry_price, ..view::PositionBasis::default() },
            realized_pnl: None,
            unrealized_pnl,
        });
    }
    // The reply is the whole set of the futures account's positions (GET cfm/positions is one
    // unpaginated list), so it states that account's inventory: these, and no other; none when
    // it is empty.
    events.push(Event::PositionEvidence {
        origin: ORIGIN.to_owned(),
        account: format!("{account}:fcm"),
        fact: view::PositionFact::WholeInventory { listings },
    });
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
            replace_scope: false,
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
            replace_scope: false,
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
                replace_scope: false,
                origin: ORIGIN.to_owned(),
                account: format!("{account}:fcm"),
                scope: Agreement::of(Scoped::of(b"fcm_sweep", id.as_bytes())),
                params,
            });
        }
        // The reply lists the sweeps that are pending or processing. It is not a history of the
        // futures wallet's transfers, so it completes no traversal.
        return Ok(events);
    }
    if let Some(err_str) = val
        .get("error")
        .or_else(|| val.get("message"))
        .and_then(Value::as_str)
    {
        return Ok(vec![Event::AccountTerms {
            replace_scope: false,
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
    // Whether the account is priced cost plus commission: the tier's rate is then the
    // commission alone, and the venue's own charges are added to it.
    if let Some(cost_plus) = val.get("has_cost_plus_commission").and_then(Value::as_bool) {
        params.push(Param {
            quantity: Quantity::of(Scoped::of(b"term", b"cost_plus_commission")),
            value: ParamValue::Flag { value: cost_plus },
        });
    }
    Ok(vec![Event::AccountTerms {
        replace_scope: true,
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
        if kind == "advanced_trade_fill" {
            let detail = &tx["advanced_trade_fill"];
            let field = |name: &str| {
                detail[name]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| {
                        DecodeError::new(ORIGIN, channel, format!("missing wallet leg {name}"))
                    })
            };
            let product = field("product_id")?;
            let side = match field("order_side")? {
                "buy" => Side::Buy,
                "sell" => Side::Sell,
                _ => {
                    return Err(DecodeError::new(
                        ORIGIN,
                        channel,
                        "unknown wallet order side",
                    ))
                }
            };
            let (base, quote) = product
                .rsplit_once('-')
                .ok_or_else(|| DecodeError::new(ORIGIN, channel, "missing wallet pair"))?;
            if base == quote || (cur != base && cur != quote) {
                return Err(DecodeError::new(
                    ORIGIN,
                    channel,
                    "foreign wallet denomination",
                ));
            }
            events.push(Event::AccountEvidence {
                origin: ORIGIN.to_owned(),
                account: account.to_owned(),
                asset: asset(cur),
                fact: view::AccountFact::WalletLeg {
                    posting_id: tx_posting_id.clone(),
                    leg: view::event::WalletLeg {
                        listing: listing(product),
                        order_id: field("order_id")?.to_owned(),
                        side,
                        price: parse_q_value(ORIGIN, channel, "fill_price", &detail["fill_price"])?,
                        commission: parse_q_value(
                            ORIGIN,
                            channel,
                            "commission",
                            &detail["commission"],
                        )?,
                    },
                },
            });
        }
        events.push(Event::CashPosting {
            origin: ORIGIN.to_owned(),
            account: account.to_owned(),
            asset: asset(cur),
            posting_id: tx_posting_id.clone(),
            amount: amt.clone(),
            kind,
            effective_at: effective_at.clone(),
            order: None,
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
                            let entry_price = match p.get("entry_vwap").filter(|v| {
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
                                basis: view::PositionBasis { entry_price, ..view::PositionBasis::default() },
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
                events.push(margin_recourse(account, &fcm_account));
                if !params.is_empty() {
                    events.push(Event::AccountTerms {
                        replace_scope: false,
                        origin: ORIGIN.to_owned(),
                        account: fcm_account.clone(),
                        scope: fcm_scope.clone(),
                        params,
                    });
                }
                // The futures account's cash is the segregated `cfm_usd_balance` (never the
                // combined `total_usd_balance`); what it may use is `futures_buying_power`, as
                // the REST summary states it (`decode_fcm_balance`).
                let cfm_cash = match fcm
                    .get("cfm_usd_balance")
                    .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "cfm_usd_balance", v)?),
                    None => None,
                };
                let buying_power = match fcm
                    .get("futures_buying_power")
                    .filter(|v| !v.is_null() && !matches!(v, Value::String(s) if s.is_empty()))
                {
                    Some(v) => Some(parse_q_value(ORIGIN, channel, "futures_buying_power", v)?),
                    None => None,
                };
                if cfm_cash.is_some() {
                    events.push(Event::BalanceAttested {
                        origin: ORIGIN.to_owned(),
                        account: fcm_account.clone(),
                        asset: usd_asset(),
                        total_cash: cfm_cash,
                        available: buying_power,
                        hold: None,
                        net_liquidation: None,
                        as_of: None,
                        includes: None,
                        params: Vec::new(),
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

    /// Read a standalone payload as the checked-in declarations bind its channel.
    fn decode(channel: &str, account: &str, stream_id: u64, payload: &[u8]) -> Result<Vec<Event>, DecodeError> {
        crate::declared_frame(ORIGIN, channel, account, stream_id, payload)
    }

    #[test]
    fn product_assets_and_unified_book_are_separate_names() {
        // Public identity fields, 2026-12-12 23:34 UTC products response.
        let raw = br#"{"products":[
          {"product_id":"BTC-USD","base_currency_id":"BTC","quote_currency_id":"USD","alias":"","alias_to":["BTC-USDC"]},
          {"product_id":"BTC-USDC","base_currency_id":"BTC","quote_currency_id":"USDC","alias":"BTC-USD","alias_to":[]}
        ]}"#;
        let rows = decode("rest/products", "", 1, raw).expect("declarations");
        assert_eq!(rows.len(), 2);
        for (event, quote) in rows.iter().zip(["USD", "USDC"]) {
            let Event::ListingDeclared { params, .. } = event else { panic!("not a listing") };
            for (role, code) in [("base_currency", "BTC"), ("quote_currency", quote)] {
                assert!(params.iter().any(|p| p.quantity.id().registry() == b"term"
                    && p.quantity.id().code() == role.as_bytes()
                    && matches!(&p.value, ParamValue::Asset { asset: a } if *a == asset(code))));
            }
            assert!(params.iter().any(|p| matches!(&p.value, ParamValue::Quantity { quantity }
                if quantity.id().registry() == b"coinbase unified book" && quantity.id().code() == b"BTC-USD")));
            assert!(!params.iter().any(|p| matches!(p.value, ParamValue::Agreement { .. })));
        }
        let invalid = br#"{"product_id":"BTC-USD","base_currency_id":42}"#;
        assert!(decode("rest/product", "", 1, invalid).is_err());
    }

    #[test]
    fn decode_cfm_sweeps_handles_empty_pending_403_and_rejects_malformed() {
        let empty =
            decode("rest/cfm_sweeps", "acct", 0, br#"{"sweeps":[]}"#).expect("empty sweeps");
        assert!(empty.is_empty(), "open requests only: no traversal is completed");

        let pending = decode(
            "rest/cfm_sweeps",
            "acct",
            0,
            br#"{"sweeps":[{"id":"sw-1","status":"PENDING","requested_amount":{"value":"25.50","currency":"USD"}}]}"#,
        )
        .expect("pending sweep");
        assert_eq!(pending.len(), 1);
        assert!(matches!(pending[0], Event::AccountTerms { .. }));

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
        // The futures account's cash is what it holds; what it may use is its buying power.
        let buying_power = parse_q_value(
            ORIGIN,
            "rest/balance_summary",
            "futures_buying_power",
            &Value::String("104.99".to_owned()),
        )
        .expect("a decimal");
        assert!(evs.iter().any(|e| matches!(
            e,
            Event::BalanceAttested { account, total_cash: Some(c), available: Some(a), .. }
                if account == "cb-acct:fcm" && c.is_zero() && *a == buying_power
        )));
        assert!(evs.iter().any(|e| matches!(e, Event::AccountTerms { account, .. } if account == "cb-acct:fcm")));

        let ws_live = br#"{"channel":"futures_balance_summary","events":[{"type":"snapshot","fcm_balance_summary":{"futures_buying_power":"104.99","total_usd_balance":"0.16","cbi_usd_balance":"0.16","cfm_usd_balance":"0"}}]}"#;
        let ws_evs = decode("ws/user", "cb-acct", 0, ws_live).expect("ws fcm");
        assert!(ws_evs.iter().any(|e| matches!(
            e,
            Event::BalanceAttested { account, total_cash: Some(c), available: Some(a), .. }
                if account == "cb-acct:fcm" && c.is_zero() && *a == buying_power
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

    #[test]
    fn cde_future_declares_contract_root_unit_and_code_from_recorded_fixture() {
        let raw = include_str!("../../../rows/evidence/fixtures/coinbase/rest_product_cde_future.json");
        let fixture: Value = serde_json::from_str(raw).expect("fixture json");
        let payload = serde_json::to_vec(fixture.get("payload").expect("payload")).expect("bytes");
        let evs = decode("rest/products", "", 0, &payload).expect("decode cde product");
        let params = evs
            .iter()
            .find_map(|ev| {
                if let Event::ListingDeclared { params, .. } = ev {
                    Some(params)
                } else {
                    None
                }
            })
            .expect("listing declared");
        let has = |term: &[u8], reg: &[u8], code: &[u8]| {
            params.iter().any(|p| {
                p.quantity.id().registry() == b"term"
                    && p.quantity.id().code() == term
                    && matches!(
                        &p.value,
                        ParamValue::Quantity { quantity }
                            if quantity.id().registry() == reg && quantity.id().code() == code
                    )
            })
        };
        assert!(has(b"contract_root_unit", b"coinbase contract_root_unit", b"BTC"));
        assert!(has(b"contract_code", b"coinbase contract_code", b"BIP"));
        assert!(has(
            b"futures_asset_type",
            b"coinbase futures_asset_type",
            b"FUTURES_ASSET_TYPE_CRYPTO"
        ));
        // Adversarial: spot product with no future_product_details emits no contract_root_unit.
        let spot = br#"{"products":[{"product_id":"BTC-USD","product_type":"SPOT","base_currency_id":"BTC","quote_currency_id":"USD","price_increment":"0.01","base_increment":"0.00000001"}]}"#;
        let spot_evs = decode("rest/products", "", 0, spot).expect("spot");
        let spot_params = spot_evs
            .iter()
            .find_map(|ev| {
                if let Event::ListingDeclared { params, .. } = ev {
                    Some(params)
                } else {
                    None
                }
            })
            .expect("spot listing");
        assert!(!spot_params
            .iter()
            .any(|p| p.quantity.id().code() == b"contract_root_unit"));
    }
}
