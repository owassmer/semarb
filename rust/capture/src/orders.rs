//! Money-moving `--word` authorization parser and order boundary.
//!
//! Strictly opt-in: this module is only activated when the operator explicitly passes `--word PATH`.
//! Every candidate order arriving on the mode-0600 Unix submission socket must satisfy:
//! 1. Origin is in `word.acting`
//! 2. Monotonic deadline has not passed on `CLOCK_MONOTONIC_RAW`
//! 3. `view.check_funded(...)` returns `Funded::Admits`
//! 4. `view.check_loss_room(...)` returns `Some(LossRoom::Within)`
//! 5. `Record::OrderIntent` is committed durably via `F_FULLFSYNC` (`append_durable`) BEFORE any
//!    signed HTTP bytes are written to the venue socket.

use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use exact::decimal::{read as read_decimal, Exponents};
use exact::funding::{Funded, LossRoom};
use exact::name::{Asset, Scoped};
use exact::num::Q;
use intake::Fold;
use serde_json::{json, Value};
use tape::clock;
use tape::record::Record;
use tape::store::TapeWriter;
use tape::submission::Submissions;
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::sign::Header;
use wire::tls::TrustStore;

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

/// Serve order submissions on a mode-0600 Unix socket, folding live custody records and
/// recording every refusal or dispatch outcome onto the tape.
pub fn serve_order_boundary(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    kalshi_rest_host: String,
    word: WordSpec,
    stop: StopSignal,
) {
    let rx = writer.subscribe(4096);
    let mut fold = Fold::new();
    let now = clock::now();
    fold.view_mut().apply(
        0,
        view::Stamp {
            wall_ns: now.wall_ns,
            monotonic_ns: now.monotonic_ns,
        },
        &view::Event::WordStated {
            bound_asset: Asset::of(Scoped::of(b"asset", word.bound_asset_code.as_bytes())),
            bound_loss: word.bound_loss.clone(),
            acting: word.acting.clone(),
        },
    );

    while !stop.is_stopped() {
        while let Ok(env) = rx.try_recv() {
            let _ = fold.take(&env);
        }
        match submissions.try_accept() {
            Ok(Some(payload)) => {
                while let Ok(env) = rx.try_recv() {
                    let _ = fold.take(&env);
                }
                handle_order(
                    &payload,
                    &mut fold,
                    &writer,
                    &creds,
                    &trust,
                    &kalshi_rest_host,
                    &stop,
                );
            }
            Ok(None) => stop.sleep_interruptible(Duration::from_millis(25)),
            Err(_) => stop.sleep_interruptible(Duration::from_millis(50)),
        }
    }
}

fn record_refusal(writer: &TapeWriter, client_order_id: &str, reason: &str) {
    let _ = writer.append(Record::OrderOutcome {
        client_order_id: client_order_id.to_owned(),
        sent: false,
        detail: reason.to_owned(),
    });
}

fn handle_order(
    payload: &[u8],
    fold: &mut Fold,
    writer: &TapeWriter,
    creds: &Credentials,
    trust: &TrustStore,
    kalshi_rest_host: &str,
    stop: &StopSignal,
) {
    let Ok(req) = serde_json::from_slice::<Value>(payload) else {
        return;
    };
    let Some(client_order_id) = req["client_order_id"].as_str() else {
        return;
    };
    let Some(origin) = req["origin"].as_str() else {
        record_refusal(writer, client_order_id, "missing_origin");
        return;
    };
    let Some(method) = req["method"].as_str() else {
        record_refusal(writer, client_order_id, "missing_method");
        return;
    };
    let Some(target) = req["target"].as_str() else {
        record_refusal(writer, client_order_id, "missing_target");
        return;
    };
    let Some(debit_str) = req["worst_debit"].as_str() else {
        record_refusal(writer, client_order_id, "missing_worst_debit");
        return;
    };
    let Some(loss_str) = req["worst_loss"].as_str() else {
        record_refusal(writer, client_order_id, "missing_worst_loss");
        return;
    };
    let Some(deadline_mono) = req["deadline_monotonic_ns"].as_u64() else {
        record_refusal(writer, client_order_id, "missing_deadline");
        return;
    };
    let Some(asset_code) = req["asset"].as_str() else {
        record_refusal(writer, client_order_id, "missing_asset");
        return;
    };

    if clock::now().monotonic_ns > deadline_mono {
        record_refusal(writer, client_order_id, "deadline_expired");
        return;
    }
    let Some(worst_debit) = read_decimal(debit_str.as_bytes(), Exponents::None) else {
        record_refusal(writer, client_order_id, "invalid_worst_debit");
        return;
    };
    let Some(worst_loss) = read_decimal(loss_str.as_bytes(), Exponents::None) else {
        record_refusal(writer, client_order_id, "invalid_worst_loss");
        return;
    };

    let account = creds.account_id(origin);
    let asset = Asset::of(Scoped::of(b"asset", asset_code.as_bytes()));

    match fold.view().check_loss_room(origin, &worst_loss) {
        Some(LossRoom::Within { .. }) => {}
        Some(LossRoom::Exceeded { .. }) => {
            record_refusal(writer, client_order_id, "word_loss_room_exceeded");
            return;
        }
        None => {
            record_refusal(writer, client_order_id, "origin_not_permitted_by_word");
            return;
        }
    }

    match fold.view().check_funded(origin, account, &asset, &worst_debit) {
        Funded::Admits { .. } => {}
        Funded::Short { .. } => {
            record_refusal(writer, client_order_id, "insufficient_buying_power");
            return;
        }
        Funded::Unshown => {
            record_refusal(writer, client_order_id, "balance_unproven");
            return;
        }
    }

    let Some(signer) = creds.get(origin) else {
        record_refusal(writer, client_order_id, "no_credentials_for_origin");
        return;
    };
    let host = match origin {
        "kalshi" => kalshi_rest_host,
        "polymarket-us" => "api.polymarket.us",
        "coinbase" => "api.coinbase.com",
        _ => {
            record_refusal(writer, client_order_id, "unsupported_order_origin");
            return;
        }
    };
    let body_bytes = match req.get("body") {
        Some(b) if !b.is_null() => b.to_string().into_bytes(),
        _ => Vec::new(),
    };

    // 1. Write-ahead F_FULLFSYNC durable intent BEFORE touching the wire!
    let intent_meta = json!({
        "asset": asset_code,
        "worst_debit": debit_str,
        "worst_loss": loss_str,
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
        deadline_monotonic_ns: deadline_mono,
        payload: intent_meta,
    };
    let Ok(intent_env) = writer.append_durable(intent) else {
        record_refusal(writer, client_order_id, "wal_fsync_failed");
        return;
    };
    let _ = fold.take(&intent_env);

    // 2. Final deadline check right before socket write
    if clock::now().monotonic_ns > deadline_mono {
        record_refusal(writer, client_order_id, "deadline_expired_after_wal");
        return;
    }

    // 3. Sign & send
    let path_only = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    let Ok(mut headers) = signer.sign_request(method, host, path_only) else {
        record_refusal(writer, client_order_id, "signing_failed");
        return;
    };
    headers.push(Header::plain("Content-Type", "application/json"));

    let dispatch = HttpConnection::connect(
        host,
        443,
        trust,
        Duration::from_secs(5),
        Some(Duration::from_secs(10)),
    )
    .and_then(|mut conn| {
        let _guard = stop.register(conn.shutdown_handle()?);
        let body_opt = if body_bytes.is_empty() {
            None
        } else {
            Some(body_bytes.as_slice())
        };
        conn.request(method, target, &headers, body_opt, stop.flag())
    });

    match dispatch {
        Ok(resp) => {
            let _ = writer.append(Record::OrderOutcome {
                client_order_id: client_order_id.to_owned(),
                sent: true,
                detail: format!("http {}", resp.status),
            });
        }
        Err(err) => {
            record_refusal(writer, client_order_id, &format!("wire_error: {err}"));
        }
    }
}
