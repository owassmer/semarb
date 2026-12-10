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

use codec::order_wire::{decode_order_wire, OrderQtyWire};
use exact::certificate::Verdict;
use exact::decimal::{read as read_decimal, Exponents};
use exact::funding::{
    binary_order_debit, linear_order_bounds, quote_buy_order_bounds, Funded, LossRoom, OrderSpec,
};
use exact::instant::UtcInstant;
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, Q};
use exact::opt::Opt;
use exact::schema::Side;
use intake::Fold;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, DispatchStatus, Record};
use tape::store::{TapeReader, TapeWriter};
use tape::submission::{PendingSubmission, Submissions};
use view::terms::utc_from_wall_ns;
use view::{EndpointDecision, View};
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

fn read_json_q(val: &Value) -> Option<Q> {
    match val {
        Value::String(s) => read_decimal(s.as_bytes(), Exponents::None),
        Value::Number(n) => read_decimal(n.to_string().as_bytes(), Exponents::None),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => None,
    }
}

/// Independently recompute the exact worst-case cash debit and worst-case loss directly from the
/// exact wire order payload and live `View` (combining payload-declared listing/account terms with
/// active document-stated venue terms at `at`) via `#![no_std]` `exact::funding`.
///
/// 100% venue-agnostic: zero hardcoded venue fee rates, rebates, precisions, payouts, contract
/// multipliers, or endpoint paths live in the gate. Any missing venue term, missing listing term,
/// missing account fee tier, expired schedule, or undeclared wire origin fails closed.
pub fn recompute_wire_order_bounds_at(
    view: Option<&View>,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    body: Option<&Value>,
    at: &UtcInstant,
) -> Result<(Q, Q), &'static str> {
    let Some(v) = view else {
        return Err("missing_view_listing_terms");
    };
    match v.check_order_endpoint(origin, method, target, at) {
        EndpointDecision::AllowedCancel => return Ok((Q::zero(), Q::zero())),
        EndpointDecision::AllowedSubmit => {}
        EndpointDecision::Denied => {
            if v.venue_terms().keys().any(|(o, _)| o == origin) {
                return Err("endpoint_not_allowlisted");
            }
            let Some(raw_body) = body else {
                return Err("missing_order_body");
            };
            let _ = decode_order_wire(origin, raw_body, v)?;
            return Err("missing_venue_terms");
        }
    }
    let Some(raw_body) = body else {
        return Err("missing_order_body");
    };
    let wire = decode_order_wire(origin, raw_body, v)?;
    let terms = v.resolve_venue_terms(origin, account, &wire.listing_code, None, &wire.tags, at)?;

    match wire.qty {
        OrderQtyWire::QuoteBuy { quote_size } => {
            if !matches!(wire.side, Side::Buy) {
                return Err("invalid_order_body_bounds");
            }
            match quote_buy_order_bounds(&quote_size, &[terms.taker_fee], &terms.balance_grid) {
                Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                Opt::None => Err("invalid_order_body_bounds"),
            }
        }
        OrderQtyWire::ContractsAtLimit {
            qty,
            limit_price,
            max_fill_price,
        } => {
            if terms.is_binary {
                let spec = OrderSpec {
                    side: wire.side,
                    quantity: qty,
                    limit: limit_price,
                    least_fill: terms.least_fill,
                    price_tick: terms.price_tick,
                };
                match binary_order_debit(
                    &spec,
                    &terms.full_payout,
                    &[terms.taker_fee],
                    &terms.balance_grid,
                ) {
                    Opt::Some { value } => Ok((value.clone(), value)),
                    Opt::None => Err("invalid_order_body_bounds"),
                }
            } else {
                if terms.short_unbounded && matches!(wire.side, Side::Sell) {
                    return Err("unbounded_short_derivative");
                }
                let effective_qty = qty.mul(&terms.contract_size);
                let max_px = match max_fill_price {
                    Some(value) => Opt::Some { value },
                    None => Opt::None,
                };
                match linear_order_bounds(
                    wire.side,
                    &effective_qty,
                    &limit_price,
                    &max_px,
                    false,
                    &Opt::None,
                    &[terms.taker_fee],
                    &terms.balance_grid,
                ) {
                    Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                    Opt::None => Err("invalid_order_body_bounds"),
                }
            }
        }
    }
}

/// Convenience wrapper evaluating [`recompute_wire_order_bounds_at`] at `view.current_utc()`
/// (or the host UTC clock if the view has no non-zero stamp yet).
pub fn recompute_wire_order_bounds_with_view(
    view: Option<&View>,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    body: Option<&Value>,
) -> Result<(Q, Q), &'static str> {
    let at = match view.and_then(View::current_utc) {
        Some(ts) => ts,
        None => utc_from_wall_ns(clock::now().wall_ns),
    };
    recompute_wire_order_bounds_at(view, origin, account, method, target, body, &at)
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
    if let Err(err) = fold.load_default_venue_terms() {
        eprintln!("capture: order-boundary failed to load venue terms: {err}");
        stop.trigger("order_boundary_venue_terms_failed");
        return;
    }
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
    let now_utc = utc_from_wall_ns(clock::now().wall_ns);
    let ep_decision = fold
        .view()
        .check_order_endpoint(origin, method, target, &now_utc);
    if matches!(ep_decision, EndpointDecision::Denied) {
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
    let is_cancel = matches!(ep_decision, EndpointDecision::AllowedCancel);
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
    let (body_debit, body_loss) = match recompute_wire_order_bounds_at(
        Some(fold.view()),
        origin,
        account,
        method,
        target,
        req.get("body"),
        &now_utc,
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
                    let path_only = match target.split_once('?') {
                        Some((p, _)) => p,
                        None => target,
                    };
                    path_only.rsplit('/').next().filter(|s| !s.is_empty())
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

    if let Some(raw_body) = req.get("body") {
        if !is_cancel {
            if let Ok(wire) = decode_order_wire(origin, raw_body, fold.view()) {
                if !fold.view().check_shard_funded(
                    origin,
                    account,
                    &wire.listing_code,
                    &effective_debit,
                ) {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        "insufficient_shard_balance",
                    );
                    return;
                }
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
                let frame = if !resp.body.is_empty() && origin == "kalshi" {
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
            400..=499 => {
                let err_code = match serde_json::from_slice::<Value>(&resp.body) {
                    Ok(v) => v
                        .get("error")
                        .and_then(|e| e.get("code"))
                        .and_then(Value::as_str)
                        .map(str::to_owned),
                    Err(_) => None,
                };
                let msg = match err_code {
                    Some(code) if !code.is_empty() => {
                        format!("http {} rejected ({code})", resp.status)
                    }
                    _ => format!("http {} rejected", resp.status),
                };
                (DispatchStatus::VenueRejected, false, msg, None)
            }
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
