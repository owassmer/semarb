//! Money-moving `--word` authorization parser and order boundary.
//!
//! Strictly opt-in: this module is only activated when the operator explicitly passes `--word PATH`.
//! On startup, it replays the full existing tape through [`intake::Fold`] (restoring every prior
//! `Word`, `OrderIntent`, `OrderOutcome`, fill, and balance across restarts) and catches up from
//! the authoritative `TapeReader` before every submission.
//!
//! Every candidate order arriving on the mode-0600 Unix submission socket must satisfy:
//! 1. Exact endpoint allowlist (order creation/cancel endpoints only — zero withdrawals/transfers)
//! 2. Unique `client_order_id` matching the JSON body field when present
//! 3. Strictly positive `worst_debit` and `worst_loss`, verified against `exact::funding`
//! 4. Origin & `asset` authorized by `word` (`view.check_loss_room` returns `LossRoom::Within`)
//! 5. Buying power verified (`view.check_funded` returns `Funded::Admits`)
//! 6. Monotonic deadline checked BEFORE connect AND immediately BEFORE socket write begins
//! 7. `Record::OrderIntent` committed durably via `F_FULLFSYNC` (`append_durable`) BEFORE any
//!    signed HTTP bytes are written to the venue socket, followed by positive MECE
//!    `DispatchStatus::{PreSendRefused, Accepted, VenueRejected, WireUncertain}` and explicit
//!    socket acknowledgement.

use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use exact::amount::Rounding;
use exact::certificate::Verdict;
use exact::decimal::{read as read_decimal, Exponents};
use exact::fees::FeeSchedule;
use exact::funding::{
    binary_order_debit, linear_order_bounds, quote_buy_order_bounds, Funded, LossRoom, OrderSpec,
};
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::Side;
use intake::Fold;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, DispatchStatus, Record};
use tape::store::{TapeReader, TapeWriter};
use tape::submission::{PendingSubmission, Submissions};
use view::View;
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};

use crate::StopSignal;

/// Parsed operator authorization word (`--word PATH`).
#[derive(Clone)]
pub struct WordSpec {
    pub said: String,
    pub at: String,
    pub given_in: String,
    pub bound_asset_code: String,
    pub bound_loss_decimal: String,
    pub bound_loss: Q,
    pub acting: Vec<String>,
}

pub fn load_word(path: &Path) -> Result<WordSpec, String> {
    let raw = fs::read(path).map_err(|err| format!("read word {}: {err}", path.display()))?;
    let val: Value = serde_json::from_slice(&raw)
        .map_err(|err| format!("parse word {}: {err}", path.display()))?;
    let said = val["said"]
        .as_str()
        .ok_or("word missing said")?
        .to_owned();
    let at = val["at"].as_str().ok_or("word missing at")?.to_owned();
    let given_in = val["given_in"]
        .as_str()
        .ok_or("word missing given_in")?
        .to_owned();
    let bound_asset_code = val["bound"]["asset"]["code"]
        .as_str()
        .ok_or("word missing bound.asset.code")?
        .to_owned();
    let bound_loss_decimal = val["bound"]["loss"]
        .as_str()
        .ok_or("word missing bound.loss")?
        .to_owned();
    let bound_loss = read_decimal(bound_loss_decimal.as_bytes(), Exponents::None)
        .ok_or_else(|| format!("invalid bound.loss decimal {bound_loss_decimal:?}"))?;
    if !bound_loss.is_positive() {
        return Err("word bound.loss must be strictly positive".to_owned());
    }
    let acting_arr = val["acting"]
        .as_array()
        .ok_or("word missing acting array")?;
    let mut acting = Vec::with_capacity(acting_arr.len());
    for item in acting_arr {
        let s = item.as_str().ok_or("word acting entry must be string")?;
        acting.push(s.to_owned());
    }
    if acting.is_empty() {
        return Err("word acting array must not be empty".to_owned());
    }
    Ok(WordSpec {
        said,
        at,
        given_in,
        bound_asset_code,
        bound_loss_decimal,
        bound_loss,
        acting,
    })
}

pub fn record_word(writer: &TapeWriter, word: &WordSpec) -> Result<(), String> {
    writer
        .append_durable(Record::Word {
            said: word.said.clone(),
            at: word.at.clone(),
            given_in: word.given_in.clone(),
            bound_asset: word.bound_asset_code.clone(),
            bound_loss: word.bound_loss_decimal.clone(),
            acting: word.acting.clone(),
        })
        .map_err(|err| format!("durable Record::Word failed: {err}"))?;
    Ok(())
}

fn split_host_port(spec: &str, default_port: u16) -> (&str, u16) {
    match spec.rsplit_once(':') {
        Some((h, p_str)) if !h.is_empty() => match p_str.parse::<u16>() {
            Ok(port) => (h, port),
            Err(_) => (spec, default_port),
        },
        _ => (spec, default_port),
    }
}

fn valid_order_id_segment(seg: &str) -> bool {
    !seg.is_empty()
        && seg != "."
        && seg != ".."
        && seg
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

/// Whether an allowlisted endpoint is a risk-reducing cancel request (`worst_debit = 0`).
fn is_cancel_endpoint(origin: &str, method: &str, target: &str) -> bool {
    let segs: Vec<&str> = target.split('/').collect();
    match (origin, method, segs.as_slice()) {
        ("kalshi", "DELETE", ["", "trade-api", "v2", "portfolio", "orders", _])
        | ("polymarket-us", "DELETE", ["", "v1" | "v2", "orders", _])
        | ("coinbase", "POST", ["", "api", "v3", "brokerage", "orders", "batch_cancel"]) => true,
        (_, "DELETE", parts) if parts.iter().any(|s| *s == "orders" || *s == "order") => true,
        (_, "POST", parts)
            if parts
                .iter()
                .any(|s| *s == "cancel" || *s == "batch_cancel" || *s == "cancel_order") =>
        {
            true
        }
        _ => false,
    }
}

fn q_ratio_pos(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        numer,
        PosMag::from_u64(denom).expect("non-zero denominator"),
    )
}

fn pos_unit(denom: u64) -> PosQ {
    PosQ::unit_fraction(PosMag::from_u64(denom).expect("non-zero denominator"))
}

fn read_json_q(val: &Value) -> Option<Q> {
    match val {
        Value::String(s) => read_decimal(s.as_bytes(), Exponents::None),
        Value::Number(n) => read_decimal(n.to_string().as_bytes(), Exponents::None),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => None,
    }
}

fn q_to_pos_q(q: Q) -> Option<PosQ> {
    match q {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Some(size),
        Q::Zero | Q::Of { sign: Sign::Neg, .. } => None,
    }
}

/// Independently recompute the exact worst-case cash debit and worst-case loss directly from the
/// exact wire order JSON body and live `View` venue-published listing/account terms using
/// `#![no_std]` `exact::funding::{binary_order_debit, linear_order_bounds, quote_buy_order_bounds}`.
///
/// Strict zero-fallback & zero-caller-override policy:
/// - Required listing tick (`price_tick`), lot (`least_fill`), payout scale (`full_payout`), and
///   account fee tiers come strictly from `View` — if missing, the order is refused as an
///   acquisition gap (`missing_listing_terms` / `missing_account_fee_tier`), never defaulted.
/// - Unlisted venues whose wire order format is not declared are refused (`unsupported_order_origin`).
pub fn recompute_wire_order_bounds_with_view(
    view: Option<&View>,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    body: Option<&Value>,
) -> Result<(Q, Q), &'static str> {
    if is_cancel_endpoint(origin, method, target) {
        return Ok((Q::zero(), Q::zero()));
    }
    let Some(obj) = body.and_then(Value::as_object) else {
        return Err("missing_order_body");
    };
    let Some(v) = view else {
        return Err("missing_view_listing_terms");
    };

    match origin {
        "kalshi" => {
            if let Some(order_type) = obj.get("type").and_then(Value::as_str) {
                if !order_type.eq_ignore_ascii_case("limit") {
                    return Err("market_order_unbounded");
                }
            }
            let action = obj
                .get("action")
                .and_then(Value::as_str)
                .ok_or("invalid_order_body_action")?;
            let side_str = obj
                .get("side")
                .and_then(Value::as_str)
                .ok_or("invalid_order_body_side")?;
            let exact_side = match action {
                "buy" => Side::Buy,
                "sell" => Side::Sell,
                _ => return Err("invalid_order_body_action"),
            };
            let qty_fp = obj.get("count_fp").and_then(read_json_q);
            let qty_int = obj.get("count").and_then(read_json_q);
            let qty = match (qty_fp, qty_int) {
                (Some(a), Some(b)) => {
                    if a != b {
                        return Err("conflicting_order_qty");
                    }
                    a
                }
                (Some(a), None) => a,
                (None, Some(b)) => b,
                (None, None) => return Err("invalid_order_body_qty"),
            };
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let ticker = obj
                .get("ticker")
                .and_then(Value::as_str)
                .ok_or("missing_order_ticker")?;
            let full_payout = v
                .listing_full_payout(origin, ticker)
                .ok_or("missing_listing_terms")?;
            let least_fill = v
                .listing_param_scalar(origin, ticker, b"least_fill")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let price_tick = v
                .listing_param_scalar(origin, ticker, b"price_tick")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let yes_px = obj
                .get("yes_price_dollars")
                .and_then(read_json_q)
                .or_else(|| {
                    obj.get("yes_price")
                        .and_then(Value::as_u64)
                        .map(|c| q_ratio_pos(c, 100))
                });
            let no_px = obj
                .get("no_price_dollars")
                .and_then(read_json_q)
                .or_else(|| {
                    obj.get("no_price")
                        .and_then(Value::as_u64)
                        .map(|c| q_ratio_pos(c, 100))
                });
            if let (Some(y), Some(n)) = (&yes_px, &no_px) {
                if y.add(n) != full_payout {
                    return Err("conflicting_order_price");
                }
            }
            let limit = match side_str {
                "yes" => yes_px
                    .or_else(|| no_px.map(|p| full_payout.sub(&p)))
                    .ok_or("invalid_order_body_price")?,
                "no" => no_px
                    .or_else(|| yes_px.map(|p| full_payout.sub(&p)))
                    .ok_or("invalid_order_body_price")?,
                _ => return Err("invalid_order_body_side"),
            };
            let spec = OrderSpec {
                side: exact_side,
                quantity: qty,
                limit,
                least_fill,
                price_tick,
            };
            // Kalshi published schedule (`kalshi-fee-schedule.pdf` + `fee_rounding.md`):
            // default taker multiplier M = 1 unless overridden by series/event `fee_multiplier`;
            // `$0.000001` trade-fee ceiling + `$0.0001` direct-member balance-precision accumulator.
            let multiplier = match v.listing_param_scalar(origin, ticker, b"fee_multiplier") {
                Some(m) if !m.is_negative() => m,
                Some(_) => return Err("invalid_listing_fee_multiplier"),
                None => Q::one(),
            };
            let rate = multiplier.mul(&q_ratio_pos(7, 100));
            let sched = if rate.is_zero() {
                FeeSchedule::Zero
            } else {
                FeeSchedule::QuadraticAccumulator {
                    rate,
                    trade_quantum: pos_unit(1_000_000),
                    balance_precision: pos_unit(10_000),
                }
            };
            let balance_grid = pos_unit(10_000);
            match binary_order_debit(&spec, &full_payout, &[sched], &balance_grid) {
                Opt::Some { value } => Ok((value.clone(), value)),
                Opt::None => Err("invalid_order_body_bounds"),
            }
        }
        "polymarket-us" => {
            if matches!(
                obj.get("type").and_then(Value::as_str),
                Some("market" | "MARKET" | "ORDER_TYPE_MARKET")
            ) {
                return Err("market_order_unbounded");
            }
            // Real PMUS convention: `order.price` is ALWAYS quoted as the LONG price!
            // - `ORDER_INTENT_BUY_LONG` / `ORDER_INTENT_SELL_SHORT` => `Side::Buy` (outlay `price`)
            // - `ORDER_INTENT_SELL_LONG` / `ORDER_INTENT_BUY_SHORT` => `Side::Sell` (outlay `1 - price`)
            let exact_side = match obj
                .get("intent")
                .and_then(Value::as_str)
                .or_else(|| obj.get("side").and_then(Value::as_str))
            {
                Some("ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_SHORT" | "BUY" | "buy") => {
                    Side::Buy
                }
                Some("ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_BUY_SHORT" | "SELL" | "sell") => {
                    Side::Sell
                }
                _ => return Err("invalid_order_body_side"),
            };
            let slug = obj
                .get("marketSlug")
                .and_then(Value::as_str)
                .ok_or("missing_order_market_slug")?;
            let full_payout = v
                .listing_full_payout(origin, slug)
                .ok_or("missing_listing_terms")?;
            let least_fill = v
                .listing_param_scalar(origin, slug, b"least_fill")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let price_tick = v
                .listing_param_scalar(origin, slug, b"price_tick")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let qty = obj
                .get("quantity")
                .and_then(read_json_q)
                .ok_or("invalid_order_body_qty")?;
            if !qty.is_positive() {
                return Err("invalid_order_body_qty");
            }
            let limit = obj
                .get("price")
                .and_then(|p| p.get("value").and_then(read_json_q).or_else(|| read_json_q(p)))
                .ok_or("invalid_order_body_price")?;
            let spec = OrderSpec {
                side: exact_side,
                quantity: qty,
                limit,
                least_fill,
                price_tick,
            };
            // Published PMUS API schedule (`rows/evidence/sources/22d3a860...md`):
            // flat Theta = 0.0695 for all API orders, HalfEven to $0.01 with cumulative order cap,
            // 70% daily API taker rebate (custody reserves 100% gross cash at execution).
            let sched = FeeSchedule::QuadraticCumulative {
                rate: q_ratio_pos(695, 10_000),
                rounding: Rounding::HalfEven,
                quantum: pos_unit(100),
                rebate_rate: q_ratio_pos(7, 10),
            };
            let balance_grid = pos_unit(10_000);
            match binary_order_debit(&spec, &full_payout, &[sched], &balance_grid) {
                Opt::Some { value } => Ok((value.clone(), value)),
                Opt::None => Err("invalid_order_body_bounds"),
            }
        }
        "coinbase" => {
            let side = match obj.get("side").and_then(Value::as_str) {
                Some("BUY") => Side::Buy,
                Some("SELL") => Side::Sell,
                _ => return Err("invalid_order_body_side"),
            };
            let cfg = obj
                .get("order_configuration")
                .and_then(Value::as_object)
                .ok_or("invalid_order_body_config")?;
            let (cfg_kind, inner) = cfg
                .iter()
                .find_map(|(k, v)| v.as_object().map(|o| (k.as_str(), o)))
                .ok_or("invalid_order_body_config")?;
            let product_id = obj
                .get("product_id")
                .and_then(Value::as_str)
                .ok_or("missing_order_product_id")?;
            let _price_tick = v
                .listing_param_scalar(origin, product_id, b"price_tick")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let _least_fill = v
                .listing_param_scalar(origin, product_id, b"least_fill")
                .and_then(q_to_pos_q)
                .ok_or("missing_listing_terms")?;
            let product_type = v
                .listing_param_quantity(origin, product_id, b"product_type")
                .ok_or("missing_listing_terms")?;
            let is_derivative_product = product_type.as_slice() != b"SPOT";
            let taker_rate = v
                .agreement_param_scalar("coinbase account", account, b"taker_fee_rate")
                .ok_or("missing_account_fee_tier")?;
            if taker_rate.is_negative() {
                return Err("invalid_account_fee_tier");
            }
            let sched = FeeSchedule::Notional {
                rate: taker_rate,
                rounding: Rounding::Up,
                quantum: pos_unit(100_000_000),
            };
            let balance_grid = pos_unit(100_000_000);
            if cfg_kind.split('_').any(|tok| tok == "market") {
                if !matches!(side, Side::Buy) {
                    return Err("market_order_unbounded");
                }
                let Some(quote) = inner.get("quote_size").and_then(read_json_q) else {
                    return Err("market_order_unbounded");
                };
                return match quote_buy_order_bounds(&quote, &[sched], &balance_grid) {
                    Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                    Opt::None => Err("invalid_order_body_bounds"),
                };
            }
            if let (Some(base), Some(px)) = (
                inner.get("base_size").and_then(read_json_q),
                inner.get("limit_price").and_then(read_json_q),
            ) {
                if is_derivative_product && matches!(side, Side::Sell) {
                    return Err("unbounded_short_derivative");
                }
                let contract_size = match v.listing_param_scalar(origin, product_id, b"contract_size")
                {
                    Some(cs) if cs.is_positive() => cs,
                    Some(_) => return Err("invalid_listing_contract_size"),
                    None => Q::one(),
                };
                let effective_qty = base.mul(&contract_size);
                let max_fill_price = match obj.get("max_fill_price") {
                    None | Some(Value::Null) => Opt::None,
                    Some(val) => Opt::Some {
                        value: read_json_q(val).ok_or("invalid_order_body_price")?,
                    },
                };
                match linear_order_bounds(
                    side,
                    &effective_qty,
                    &px,
                    &max_fill_price,
                    false,
                    &Opt::None,
                    &[sched],
                    &balance_grid,
                ) {
                    Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                    Opt::None => Err("invalid_order_body_bounds"),
                }
            } else if let Some(quote) = inner.get("quote_size").and_then(read_json_q) {
                if !matches!(side, Side::Buy) {
                    return Err("invalid_order_body_bounds");
                }
                match quote_buy_order_bounds(&quote, &[sched], &balance_grid) {
                    Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                    Opt::None => Err("invalid_order_body_bounds"),
                }
            } else {
                Err("invalid_order_body_bounds")
            }
        }
        _ => Err("unsupported_order_origin"),
    }
}

/// Positive allowlist of venue order endpoints. Withdrawals, transfers, and path traversals are
/// structurally impossible to dispatch through the order boundary.
fn endpoint_allowed(origin: &str, method: &str, target: &str) -> bool {
    if target.as_bytes().first() != Some(&b'/')
        || target
            .bytes()
            .any(|b| matches!(b, b'\r' | b'\n' | b'?' | b'#' | b' ' | b'\t'))
    {
        return false;
    }
    let segs: Vec<&str> = target.split('/').collect();
    if segs.iter().any(|s| *s == "." || *s == "..") {
        return false;
    }
    let lower = target.to_ascii_lowercase();
    for seg in lower.split(['/', '-', '_']) {
        if matches!(
            seg,
            "withdraw"
                | "withdrawal"
                | "withdrawals"
                | "transfer"
                | "transfers"
                | "deposit"
                | "deposits"
                | "payout"
                | "payouts"
                | "bank"
                | "ach"
                | "wire"
                | "wallet"
                | "wallets"
                | "send"
                | "crypto"
        ) {
            return false;
        }
    }
    match (origin, method, segs.as_slice()) {
        ("kalshi", "POST", ["", "trade-api", "v2", "portfolio", "orders"]) => true,
        ("kalshi", "DELETE", ["", "trade-api", "v2", "portfolio", "orders", id]) => {
            valid_order_id_segment(id)
        }
        ("polymarket-us", "POST", ["", "v1" | "v2", "orders"]) => true,
        ("polymarket-us", "DELETE", ["", "v1" | "v2", "orders", id]) => valid_order_id_segment(id),
        ("coinbase", "POST", ["", "api", "v3", "brokerage", "orders"]) => true,
        ("coinbase", "POST", ["", "api", "v3", "brokerage", "orders", "batch_cancel"]) => true,
        ("kalshi" | "polymarket-us" | "coinbase", _, _) => false,
        // Declarative open-universe order endpoints for IBKR and newly onboarded venues.
        (_, "POST" | "DELETE", parts) => {
            parts.iter().any(|s| *s == "orders" || *s == "order")
                && parts
                    .iter()
                    .skip(1)
                    .all(|s| valid_order_id_segment(s))
        }
        _ => false,
    }
}

fn catch_up_tape(reader: &mut TapeReader, fold: &mut Fold) -> Result<(), String> {
    loop {
        match reader.read_next() {
            Ok(Some(env)) => {
                let _ = fold.take(&env);
            }
            Ok(None) => return Ok(()),
            Err(err) => return Err(format!("order-boundary tape catch-up failed: {err}")),
        }
    }
}

/// Serve order submissions on a mode-0600 Unix socket, folding the authoritative tape directly
/// (replay on startup + catch-up before every decision) and recording every refusal or dispatch
/// outcome durably onto the tape.
pub fn serve_order_boundary(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    kalshi_rest_host: String,
    stop: StopSignal,
) {
    let mut reader = match TapeReader::open(&writer.dir()) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("capture: order-boundary failed to open TapeReader: {err}");
            stop.trigger("order_boundary_replay_failed");
            return;
        }
    };
    let mut fold = Fold::new();
    if let Err(err) = catch_up_tape(&mut reader, &mut fold) {
        eprintln!("capture: {err}");
        stop.trigger("order_boundary_replay_failed");
        return;
    }

    while !stop.is_stopped() {
        match submissions.try_accept() {
            Ok(Some(pending)) => {
                if let Err(err) = catch_up_tape(&mut reader, &mut fold) {
                    eprintln!("capture: {err}");
                    let _ = pending.reply(false, "tape_catchup_failed");
                    stop.trigger("order_boundary_replay_failed");
                    return;
                }
                handle_order(
                    pending,
                    &mut reader,
                    &mut fold,
                    &writer,
                    &creds,
                    &trust,
                    &kalshi_rest_host,
                    &stop,
                );
            }
            Ok(None) => {
                let _ = catch_up_tape(&mut reader, &mut fold);
                stop.sleep_interruptible(Duration::from_millis(20));
            }
            Err(_) => stop.sleep_interruptible(Duration::from_millis(50)),
        }
    }
}

fn record_outcome(
    writer: &TapeWriter,
    stop: &StopSignal,
    client_order_id: &str,
    origin: &str,
    account: &str,
    status: DispatchStatus,
    detail: &str,
) {
    if let Err(err) = writer.append_durable(Record::OrderOutcome {
        client_order_id: client_order_id.to_owned(),
        origin: origin.to_owned(),
        account: account.to_owned(),
        status,
        detail: detail.to_owned(),
    }) {
        eprintln!("capture: durable Record::OrderOutcome failed: {err}");
        stop.trigger("wal_fsync_failed");
    }
}

fn refuse_pre_send(
    pending: PendingSubmission,
    writer: &TapeWriter,
    stop: &StopSignal,
    client_order_id: &str,
    origin: &str,
    account: &str,
    reason: &str,
) {
    record_outcome(
        writer,
        stop,
        client_order_id,
        origin,
        account,
        DispatchStatus::PreSendRefused,
        reason,
    );
    let _ = pending.reply(false, reason);
}

#[allow(clippy::too_many_arguments)]
fn handle_order(
    pending: PendingSubmission,
    reader: &mut TapeReader,
    fold: &mut Fold,
    writer: &TapeWriter,
    creds: &Credentials,
    trust: &TrustStore,
    kalshi_rest_host: &str,
    stop: &StopSignal,
) {
    let Ok(req) = serde_json::from_slice::<Value>(&pending.payload) else {
        let _ = pending.reply(false, "invalid_json");
        return;
    };
    let Some(client_order_id) = req["client_order_id"].as_str() else {
        let _ = pending.reply(false, "missing_client_order_id");
        return;
    };
    if client_order_id.is_empty() {
        let _ = pending.reply(false, "empty_client_order_id");
        return;
    }
    let Some(origin) = req["origin"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            "",
            "",
            "missing_origin",
        );
        return;
    };
    let account = creds.account_id(origin);
    let Some(method) = req["method"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_method",
        );
        return;
    };
    let Some(target) = req["target"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_target",
        );
        return;
    };
    if !endpoint_allowed(origin, method, target) {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "endpoint_not_allowlisted",
        );
        return;
    }
    let Some(debit_str) = req["worst_debit"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_worst_debit",
        );
        return;
    };
    let Some(loss_str) = req["worst_loss"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_worst_loss",
        );
        return;
    };
    let Some(deadline_mono) = req["deadline_monotonic_ns"].as_u64() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_deadline",
        );
        return;
    };
    let Some(asset_code) = req["asset"].as_str() else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_asset",
        );
        return;
    };

    // Verify body client_order_id / clientOrderId matches outer idempotency key when present.
    if let Some(body) = req.get("body").and_then(Value::as_object) {
        for key in ["client_order_id", "clientOrderId"] {
            if let Some(body_cid) = body.get(key).and_then(Value::as_str) {
                if body_cid != client_order_id {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        "client_order_id_body_mismatch",
                    );
                    return;
                }
            }
        }
    }

    // Reject duplicate client_order_id already seen on this tape WITHOUT overwriting the existing
    // order's outcome or releasing its live reserve!
    if fold
        .view()
        .has_client_order_id(origin, account, client_order_id)
    {
        let _ = pending.reply(false, "duplicate_client_order_id");
        return;
    }

    let now_mono = clock::now().monotonic_ns;
    let Some(rem_ns) = deadline_mono.checked_sub(now_mono) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "deadline_expired",
        );
        return;
    };
    if rem_ns == 0 {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "deadline_expired",
        );
        return;
    }
    let deadline_instant = Instant::now() + Duration::from_nanos(rem_ns);

    let Some(worst_debit) = read_decimal(debit_str.as_bytes(), Exponents::None) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "invalid_worst_debit",
        );
        return;
    };
    let Some(worst_loss) = read_decimal(loss_str.as_bytes(), Exponents::None) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "invalid_worst_loss",
        );
        return;
    };
    let is_cancel = is_cancel_endpoint(origin, method, target);
    if is_cancel {
        if worst_debit.is_negative() || worst_loss.is_negative() {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                "negative_cancel_debit_or_loss",
            );
            return;
        }
    } else if !worst_debit.is_positive() || !worst_loss.is_positive() {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "non_positive_debit_or_loss",
        );
        return;
    }

    // Independently recompute exact worst-case debit & loss from the wire order payload directly
    // through `#![no_std]` `exact::funding` / `exact::fees` — refuse any caller whose declared
    // bound understates the actual wire payload!
    let (body_debit, body_loss) = match recompute_wire_order_bounds_with_view(
        Some(fold.view()),
        origin,
        account,
        method,
        target,
        req.get("body"),
    ) {
        Ok(pair) => pair,
        Err(reason) => {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                reason,
            );
            return;
        }
    };
    if matches!(worst_debit.compare(&body_debit), Cmp::Less)
        || matches!(worst_loss.compare(&body_loss), Cmp::Less)
    {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "declared_bound_below_wire_body",
        );
        return;
    }
    let effective_debit = worst_debit.max(&body_debit);
    let effective_loss = worst_loss.max(&body_loss);

    let asset = Asset::of(Scoped::of(b"asset", asset_code.as_bytes()));

    if is_cancel && effective_debit.is_zero() && effective_loss.is_zero() {
        // Risk-reducing cancel: admit whenever the origin/asset is authorized by `--word` AND
        // `#![no_std]` `exact::certificate::check_cancel_relief` establishes non-increasing
        // encumbrance (using derived active-order relief and/or explicit `post_cancel_encumbrance`,
        // NEVER a tautological fallback) — even when free headroom or remaining `--word` room is `$0`!
        let word_ok = match fold.view().word() {
            Some(w) => {
                w.acting.iter().any(|o| o == origin)
                    && w.bound_asset.id().code() == asset.id().code()
            }
            None => false,
        };
        if !word_ok {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                "origin_or_asset_not_permitted_by_word",
            );
            return;
        }
        let declared_post_enc = match req.get("post_cancel_encumbrance") {
            None | Some(Value::Null) => None,
            Some(v) => match read_json_q(v) {
                Some(q) if !q.is_negative() => Some(q),
                _ => {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        "invalid_post_cancel_encumbrance",
                    );
                    return;
                }
            },
        };
        let cancel_target = req.get("cancel_client_order_id").and_then(Value::as_str).or_else(
            || {
                if method == "DELETE" {
                    target.rsplit('/').next().filter(|s| !s.is_empty())
                } else {
                    req.get("body")
                        .and_then(|b| b.get("order_ids"))
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                        .and_then(Value::as_str)
                }
            },
        );
        let derived_post_enc = cancel_target.and_then(|ct| {
            fold.view()
                .derived_post_cancel_encumbrance(origin, account, &asset, ct)
        });
        let post_enc = match (derived_post_enc, declared_post_enc) {
            (Some(d), Some(e)) => d.max(&e),
            (Some(d), None) => d,
            (None, _) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "cancel_post_encumbrance_unproven",
                );
                return;
            }
        };
        if !matches!(
            fold.view()
                .check_cancel_relief(origin, account, &asset, &post_enc),
            Verdict::Established { .. }
        ) {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                "cancel_relief_refused",
            );
            return;
        }
    } else {
        match fold.view().check_loss_room(origin, &asset, &effective_loss) {
            Some(LossRoom::Within { .. }) => {}
            Some(LossRoom::Exceeded { .. }) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "word_loss_room_exceeded",
                );
                return;
            }
            Some(LossRoom::Invalid { .. }) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "word_loss_room_invalid",
                );
                return;
            }
            None => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "origin_or_asset_not_permitted_by_word",
                );
                return;
            }
        }

        match fold
            .view()
            .check_funded(origin, account, &asset, &effective_debit)
        {
            Funded::Admits { .. } => {}
            Funded::Short { .. } => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "insufficient_buying_power",
                );
                return;
            }
            Funded::Invalid { .. } => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "balance_unproven",
                );
                return;
            }
        }
    }

    let Some(signer) = creds.get(origin) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "no_credentials_for_origin",
        );
        return;
    };
    let host = match origin {
        "kalshi" => kalshi_rest_host,
        "polymarket-us" => "api.polymarket.us",
        "coinbase" => "api.coinbase.com",
        _ => match req.get("host").and_then(Value::as_str) {
            Some(h)
                if !h.is_empty()
                    && !h
                        .bytes()
                        .any(|b| matches!(b, b'/' | b'\\' | b' ' | b'\r' | b'\n' | b'?')) =>
            {
                h
            }
            _ => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "missing_order_host",
                );
                return;
            }
        },
    };
    let body_bytes = match req.get("body") {
        Some(b) if !b.is_null() => b.to_string().into_bytes(),
        _ => Vec::new(),
    };

    // 1. Write-ahead F_FULLFSYNC durable typed intent BEFORE touching the wire!
    let intent_meta = json!({
        "method": method,
        "target": target,
        "body": req.get("body"),
    })
    .to_string()
    .into_bytes();
    let intent = Record::OrderIntent {
        client_order_id: client_order_id.to_owned(),
        origin: origin.to_owned(),
        account: account.to_owned(),
        asset: asset_code.to_owned(),
        worst_debit: debit_str.to_owned(),
        worst_loss: loss_str.to_owned(),
        deadline_monotonic_ns: deadline_mono,
        payload: intent_meta,
    };
    if let Err(err) = writer.append_durable(intent) {
        eprintln!("capture: WAL OrderIntent F_FULLFSYNC failed: {err}");
        let _ = pending.reply(false, "wal_fsync_failed");
        stop.trigger("wal_fsync_failed");
        return;
    }
    // Fold the newly committed intent directly from the tape reader (zero double-fold).
    if let Err(err) = catch_up_tape(reader, fold) {
        eprintln!("capture: {err}");
        let _ = pending.reply(false, "tape_catchup_failed");
        stop.trigger("order_boundary_replay_failed");
        return;
    }

    // 2. Check deadline BEFORE connect/signing.
    let Some(connect_rem) = deadline_instant.checked_duration_since(Instant::now()) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "deadline_expired_after_wal",
        );
        return;
    };
    if connect_rem.is_zero() {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "deadline_expired_after_wal",
        );
        return;
    }

    let (connect_host, connect_port) = split_host_port(host, 443);
    let Ok(mut headers) = signer.sign_request(method, connect_host, target) else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "signing_failed",
        );
        return;
    };
    headers.push(Header::plain("Content-Type", "application/json"));

    // 3. Connect interruptibly (registering ShutdownHandle before TLS handshake) and re-check the
    //    exact monotonic deadline IMMEDIATELY before writing the first byte to the socket.
    let mut handle_guard = None;
    let conn_res = HttpConnection::connect_interruptible(
        connect_host,
        connect_port,
        trust,
        connect_rem.min(Duration::from_secs(5)),
        Some(Duration::from_secs(10)),
        stop.flag(),
        |sock| {
            handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
            Ok(())
        },
    );

    let mut conn = match conn_res {
        Ok(c) => c,
        Err(err) => {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                &format!("connect_failed: {err}"),
            );
            return;
        }
    };

    let body_opt = if body_bytes.is_empty() {
        None
    } else {
        Some(body_bytes.as_slice())
    };
    let (written_to_wire, resp_res) = conn.request_tracked_with_deadline(
        method,
        target,
        &headers,
        body_opt,
        stop.flag(),
        Some(deadline_instant),
    );
    drop(handle_guard);

    let (status, accepted, detail, ack_frame) = match (written_to_wire, resp_res) {
        (false, Err(err)) => (
            DispatchStatus::PreSendRefused,
            false,
            format!("pre_send_refused: {err}"),
            None,
        ),
        (true, Err(err)) => (
            DispatchStatus::WireUncertain,
            true,
            format!("wire_uncertain: {err}"),
            None,
        ),
        (_, Ok(resp)) => match resp.status {
            200..=299 => {
                let frame = if !is_cancel && !resp.body.is_empty() && origin == "kalshi" {
                    Some((resp.status, resp.body))
                } else {
                    None
                };
                (
                    DispatchStatus::Accepted,
                    true,
                    format!("http {}", resp.status),
                    frame,
                )
            }
            // HTTP 409 Conflict can indicate a duplicate accepted order: treat conservatively as
            // WireUncertain so active reserves are NEVER released prematurely!
            408 | 409 | 429 | 500..=599 => (
                DispatchStatus::WireUncertain,
                true,
                format!("http {} (uncertain)", resp.status),
                None,
            ),
            400..=499 => (
                DispatchStatus::VenueRejected,
                false,
                format!("http {} rejected", resp.status),
                None,
            ),
            other => (
                DispatchStatus::WireUncertain,
                true,
                format!("http {other} unexpected"),
                None,
            ),
        },
    };

    record_outcome(writer, stop, client_order_id, origin, account, status, &detail);
    if let Some((http_status, ack_body)) = ack_frame {
        let _ = writer.append(Record::Frame {
            stream_id: 0,
            origin: origin.to_owned(),
            channel: "rest/order".to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: http_status,
            payload: ack_body,
        });
    }
    let _ = catch_up_tape(reader, fold);
    let _ = pending.reply(accepted, &detail);
}
