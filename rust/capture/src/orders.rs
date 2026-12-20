//! The order boundary: the mandate's word, the admission of an order, and its dispatch.
//!
//! Active only when the operator passes `--word PATH`. The world state is the one fold this
//! capture holds ([`crate::applier`]); an order is admitted by one reading of it, taken through
//! the [`Ledger`] at everything sequenced before the request was handled. This module folds
//! nothing and reads nothing back from the tape.
//!
//! An order on the mode-0600 submission socket leaves for the venue when [`admit`] admits it,
//! its `Record::OrderIntent` is durable (`append_durable`, `F_FULLFSYNC`) and its deadline has
//! not passed, in that order. The next order is admitted against a state that already holds
//! this one's reserve, because its reading is taken at a cut past this intent. The outcome is
//! recorded as exactly one of `DispatchStatus::{PreSendRefused, Accepted, VenueRejected,
//! WireUncertain}` and acknowledged on the socket.

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io;
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

#[cfg(test)]
use codec::ibkr::place_order_from_wire_json;
use codec::ibkr::{Request as TwsRequest, TwsMessage};
pub use codec::order_wire::recompute_wire_order_bounds_at;
use codec::order_wire::{
    check_body_idempotency_bytes, decode_order_wire, decode_order_wire_bytes,
    encode_order_cancellation, encode_order_submission, format_wire_decimal,
    place_order_from_wire_bytes, recompute_wire_order_bounds_for_decoded, write_json_str,
    write_order_body_bytes, CancelTemplate, DecodedOrderWire, OutboundCancel, OutboundOrderIntent,
    TimeInForce,
};
use exact::certificate::Verdict;
use exact::decimal::{read as read_decimal, Exponents};
use exact::funding::Funded;
use exact::instant::UtcInstant;
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, Q};
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, DispatchStatus, Record, Seq};
use tape::store::TapeWriter;
use tape::submission::{Incoming, PendingSubmission, Progress, Submissions};
use view::terms::{endpoint_rule_matches, utc_from_wall_ns};
use view::{Act, EndpointDecision, OrderEndpointConfig, OrderRequest, OrderTransport, View};
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::poll::{WakeHandle, WakeablePoll};
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};
use wire::tws::TwsConnection;
use wire::write::WriteProbe;

pub mod audit;
mod broker;
pub mod catalog;
mod pins;
pub(crate) mod prepare;
pub(crate) mod reactor;
#[cfg(test)]
mod drills;
pub(crate) mod exercise;
mod http;
pub use catalog::CatalogClient;
pub use pins::PinSource;
use crate::applier::{Ended, Ledger};
use crate::governor::{Priority, RateGovernor};
use crate::{HandleGuard, StopSignal, TwsConfig};

mod connections;
pub(crate) use connections::Warmup;
use connections::{Pool as OrderHttpPool, Purpose};

/// Parsed operator authorization word (`--word PATH`).
#[derive(Clone)]
pub struct WordSpec {
    pub said: String,
    pub at: String,
    pub given_in: String,
    pub acting: Vec<String>,
    /// SHA-256 of the first envelope of the tape this word was given for, when it names one.
    pub tape: Option<[u8; 32]>,
}

pub fn load_word(path: &Path) -> Result<WordSpec, String> {
    let raw = fs::read(path).map_err(|err| format!("read word {}: {err}", path.display()))?;
    let val: Value = serde_json::from_slice(&raw)
        .map_err(|err| format!("parse word {}: {err}", path.display()))?;
    let said = val["said"].as_str().ok_or("word missing said")?.to_owned();
    let at = val["at"].as_str().ok_or("word missing at")?.to_owned();
    let given_in = val["given_in"]
        .as_str()
        .ok_or("word missing given_in")?
        .to_owned();
    // The bankroll is each acting account's venue-reported balance. A word that states an
    // amount is not this mandate, and reading past the amount would misstate what was said.
    if val.get("bound").is_some() {
        return Err("word states an amount; the standing mandate has none".to_owned());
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
    let tape = match val.get("tape") {
        None | Some(Value::Null) => None,
        Some(named) => Some(
            serde_json::from_value::<[u8; 32]>(named.clone())
                .map_err(|err| format!("word tape is not a SHA-256 digest: {err}"))?,
        ),
    };
    Ok(WordSpec {
        said,
        at,
        given_in,
        acting,
        tape,
    })
}

/// The balance that funds an order and the order itself are in one clearing environment. An
/// order goes only to a host its venue's capital-environment term names as production
/// ([`admit`]); this holds the other side once, where the word is accepted: for every origin
/// the word acts on whose account feed this run reads, the feed's host is one that term names
/// as production too. `feeds` is each acting origin's feed host in this run, and `laws` every
/// capital-environment term the run declared, by origin. An acting origin with no feed in this
/// run is delivered no balance and funds nothing, so nothing is asked of it.
pub fn check_acting_feeds(
    word: &WordSpec,
    feeds: &BTreeMap<String, String>,
    laws: &BTreeMap<String, Vec<(String, view::CapitalEnvironmentSpec)>>,
) -> Result<(), String> {
    for origin in &word.acting {
        let Some(address) = feeds.get(origin) else {
            continue;
        };
        let (host, _) = split_host_port(address, 443);
        let declared = match laws.get(origin).map(Vec::as_slice) {
            Some([one]) => one,
            Some(_) | None => {
                return Err(format!(
                    "the word acts on {origin}, whose feed reads {host}, and no one \
                     capital-environment term is declared for it"
                ))
            }
        };
        let (term, law) = declared;
        match law.hosts.get(host).map(String::as_str) {
            Some("production") => {}
            Some(other) => {
                return Err(format!(
                    "the word acts on {origin}, whose feed reads {host}: {term} names that \
                     host as {other}, not production"
                ))
            }
            None => {
                return Err(format!(
                    "the word acts on {origin}, whose feed reads {host}: {term} does not name \
                     that host"
                ))
            }
        }
    }
    Ok(())
}

/// The identity of a custody tape: its first envelope, and the SHA-256 of that envelope's bytes,
/// which is what a word names.
pub fn tape_identity(writer: &TapeWriter) -> Result<(tape::record::Envelope, [u8; 32]), String> {
    // A live writer's `append_durable(Record::Began)` returns once synced to `write_ahead` while
    // the archive thread writes segment 0 asynchronously; flush before opening `TapeReader`.
    writer
        .flush()
        .map_err(|err| format!("flush tape before reading identity: {err}"))?;
    let first = tape::store::TapeReader::open(&writer.dir())
        .and_then(|mut reader| reader.read_next())
        .map_err(|err| format!("read the tape's first record: {err}"))?
        .ok_or("the tape is empty")?;
    let bytes = tape::record::encode_envelope(&first).map_err(|err| err.to_string())?;
    let digest = tape::blob::sha256_bytes(&bytes);
    Ok((first, digest))
}

/// Write the word to the tape it was given for. One word holds on one custody history: the
/// tape whose first envelope has the digest the word names. A word that names no digest is for
/// a tape no run has begun before this one; once this run has recorded it, every later start
/// of that tape needs the digest, which capture prints when it starts.
pub fn record_word(writer: &TapeWriter, word: &WordSpec, run_id: u64) -> Result<(), String> {
    match word.tape {
        Some(expected) => {
            let (first, digest) = tape_identity(writer)?;
            if first.seq.0 != 0 || digest != expected {
                return Err("the word was given for another custody tape".to_owned());
            }
        }
        None => {
            // The first run boundary on the tape is this run's own; flush so this run's `Began`
            // record is visible on the archive segments `TapeReader` reads.
            writer
                .flush()
                .map_err(|err| format!("flush tape before reading first run: {err}"))?;
            let mut reader = tape::store::TapeReader::open(&writer.dir())
                .map_err(|err| format!("read the tape: {err}"))?;
            let first_run = loop {
                match reader.read_next().map_err(|err| format!("read the tape: {err}"))? {
                    Some(env) => {
                        if let Record::Began { run_id, .. } = env.record {
                            break Some(run_id);
                        }
                    }
                    None => break None,
                }
            };
            if first_run != Some(run_id) {
                return Err(
                    "a word that names no tape holds only on a tape this run began".to_owned(),
                );
            }
        }
    }
    writer
        .append_durable(Record::Word {
            said: word.said.clone(),
            at: word.at.clone(),
            given_in: word.given_in.clone(),
            acting: word.acting.clone(),
            withdrawn_bound: None,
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

/// Convenience wrapper evaluating [`recompute_wire_order_bounds_at`] at `view.current_utc()`
/// (or the host UTC clock if the view has no non-zero stamp yet).
pub fn recompute_wire_order_bounds_with_view(
    folded: Option<&view::Folded>,
    origin: &str,
    account: &str,
    method: &str,
    target: &str,
    body: Option<&Value>,
) -> Result<(Q, Q), &'static str> {
    let at = match folded.and_then(|f| f.view.current_utc()) {
        Some(ts) => ts,
        None => utc_from_wall_ns(clock::now().wall_ns),
    };
    recompute_wire_order_bounds_at(folded, origin, account, method, target, body, &at)
}

/// Persistent length-prefixed TCP protobuf session for `OrderTransport::TwsProto` origins.
struct TwsOrderSession {
    origin: String,
    channel: String,
    broken: bool,
    pending: BTreeMap<(i32, bool), (Instant, Dispatch)>,
    conn: TwsConnection,
    _guard: crate::HandleGuard,
    account: String,
    next_order_id: i32,
    client_id: u32,
}

impl TwsOrderSession {
    fn connect(
        addr: &str,
        tws_cfg: Option<&TwsConfig>,
        writer: &TapeWriter,
        origin: &str,
        ack_channel: &str,
        stop: &StopSignal,
    ) -> Result<Self, String> {
        let versions = match tws_cfg {
            Some(c) => c.versions.as_str(),
            None => "v228..228 +PACEAPI",
        };
        let minimum = match tws_cfg {
            Some(c) => c.minimum,
            None => 228,
        };
        // Offset order-boundary client ID from read-only feed worker `client_id` so both can
        // share one `CaptureConfig` without colliding on IBKR Error 326! Rotate across
        // `[base + 1000, base + 1500)` on Error 326 / immediate pre-handshake EOF so an
        // orphaned IB Gateway CLOSE-WAIT slot never wedges order submission.
        // classified(wire_fact): disjoint client-id rotation span for IBKR order channel
        const TWS_ORDER_CLIENT_ID_SPAN: u32 = 500;
        // classified(wire_fact): bounded client-id rotation attempts per connect before failing closed
        const TWS_ORDER_CLIENT_RETRY_ATTEMPTS: usize = 8;
        static TWS_ORDER_CLIENT_OFFSET: std::sync::atomic::AtomicU32 =
            std::sync::atomic::AtomicU32::new(0);
        let base_client_id = match tws_cfg {
            Some(c) => match c.client_id.checked_add(1_000) {
                Some(id) => id,
                None => c.client_id,
            },
            None => 1_042,
        };
        let mut last_err = String::new();
        for attempt in 0..TWS_ORDER_CLIENT_RETRY_ATTEMPTS {
            let offset = TWS_ORDER_CLIENT_OFFSET.load(std::sync::atomic::Ordering::Relaxed)
                % TWS_ORDER_CLIENT_ID_SPAN;
            let client_id = base_client_id.wrapping_add(offset);
            match Self::connect_once(
                origin,
                ack_channel,
                addr,
                versions,
                minimum,
                client_id,
                writer,
                stop,
            ) {
                Ok(channel) => return Ok(channel),
                Err((true, err))
                    if attempt + 1 < TWS_ORDER_CLIENT_RETRY_ATTEMPTS && !stop.is_stopped() =>
                {
                    let next_offset = (offset + 1) % TWS_ORDER_CLIENT_ID_SPAN;
                    TWS_ORDER_CLIENT_OFFSET.store(next_offset, std::sync::atomic::Ordering::Relaxed);
                    eprintln!(
                        "capture: tws order channel {origin} failed on client_id={client_id} ({err}); rotating to {}",
                        base_client_id.wrapping_add(next_offset)
                    );
                    last_err = err;
                }
                Err((_, err)) => return Err(err),
            }
        }
        Err(last_err)
    }

    #[allow(clippy::too_many_arguments)]
    fn connect_once(
        origin: &str,
        ack_channel: &str,
        addr: &str,
        versions: &str,
        minimum: u32,
        client_id: u32,
        writer: &TapeWriter,
        stop: &StopSignal,
    ) -> Result<Self, (bool, String)> {
        let mut guard_slot = None;
        let mut conn = TwsConnection::connect_interruptible(
            addr,
            versions,
            minimum,
            client_id,
            // classified(measured_machine): IBKR TWS TCP handshake timeout
            Duration::from_secs(5),
            // classified(measured_machine): IBKR TWS poll read-timeout quantum during session setup
            Some(Duration::from_millis(250)),
            stop.flag(),
            |sock| {
                guard_slot = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        )
        .map_err(|err| (false, format!("tws_connect_failed: {err}")))?;
        let _ = conn.tune_order_socket(connections::ORDER_BUSY_POLL_US);
        let guard = guard_slot.ok_or_else(|| (false, "tws_shutdown_guard_missing".to_owned()))?;

        let mut account = String::new();
        let mut next_order_id: Option<i32> = None;
        let start = Instant::now();
        // classified(measured_machine): IBKR TWS initial ManagedAccounts/NextValidId wait bound
        while start.elapsed() < Duration::from_secs(4) && !stop.is_stopped() {
            match conn.read_frame(stop.flag()) {
                Ok(raw) => {
                    if let Ok(msg) = codec::ibkr::decode_v228(&raw) {
                        if let TwsMessage::ManagedAccounts { accounts } = &msg {
                            if let Some(a) = accounts.first() {
                                account = a.clone();
                            }
                        } else if let TwsMessage::NextValidId { order_id } = &msg {
                            next_order_id = Some(*order_id);
                        } else if let TwsMessage::ErrorMessage {
                            error_code,
                            error_msg,
                            ..
                        } = &msg
                        {
                            if *error_code == Some(326) {
                                return Err((true, "tws_client_id_in_use".to_owned()));
                            }
                            eprintln!(
                                "capture: tws startup msg code={error_code:?} msg={error_msg:?}"
                            );
                        }
                    }
                    if let Err(err) = writer.append(Record::Frame {
                        stream_id: 0,
                        origin: origin.to_owned(),
                        channel: ack_channel.to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: 0,
                        payload: raw,
                    }) {
                        stop.trigger("order_boundary_record_failed");
                        return Err((false, format!("tws_startup_record_failed: {err}")));
                    }
                    if !account.is_empty() && next_order_id.is_some() {
                        break;
                    }
                }
                Err(err)
                    if err.kind() == std::io::ErrorKind::WouldBlock
                        || err.kind() == std::io::ErrorKind::TimedOut =>
                {
                    continue;
                }
                Err(err) => return Err((true, format!("tws_startup_read_failed: {err}"))),
            }
        }
        if account.is_empty() {
            return Err((false, "tws_missing_managed_accounts".to_owned()));
        }
        let next_id =
            next_order_id.ok_or_else(|| (false, "tws_missing_next_valid_id".to_owned()))?;
        conn.nonblocking().map_err(|e| (false, e.to_string()))?;
        Ok(Self {
            origin: origin.into(),
            channel: ack_channel.into(),
            broken: false,
            pending: BTreeMap::new(),
            conn,
            _guard: guard,
            account,
            next_order_id: next_id,
            client_id,
        })
    }

    fn alloc_order_id(&mut self) -> i32 {
        let id = self.next_order_id;
        self.next_order_id = self
            .next_order_id
            .checked_add(1)
            .expect("tws order_id overflow");
        id
    }
}

/// Extract an `{id}` path parameter from `target` using the venue's active [`OrderEndpointConfig`].
fn extract_endpoint_id_param<'a>(
    cfg: &OrderEndpointConfig,
    method: &str,
    target: &'a str,
) -> Option<&'a str> {
    let path_only = match target.split_once('?') {
        Some((p, _)) => p,
        None => target,
    };
    for rule in &cfg.endpoints {
        if rule.method == method && endpoint_rule_matches(rule, target, cfg.transport) {
            for (ts, asg) in rule.path.split('/').zip(path_only.split('/')) {
                if ts.as_bytes().first() == Some(&b'{')
                    && ts.as_bytes().last() == Some(&b'}')
                    // classified(wire_fact): RFC 6570 path placeholder `{x}` has minimum length 3
                    && ts.len() >= 3
                    && !asg.is_empty()
                {
                    return Some(asg);
                }
            }
        }
    }
    None
}

/// Proof of relief must name the actual destination(s), not an unrelated
/// caller-supplied ID. No reserve is released by this check or by the request.
#[allow(clippy::too_many_arguments)]
fn verify_cancel(
    view: &View,
    ep: &OrderEndpointConfig,
    origin: &str,
    account: &str,
    asset: &Asset,
    method: &str,
    target: &str,
    request: &Value,
    declared: Option<&Q>,
) -> Result<(), &'static str> {
    let mut targets = Vec::new();
    if let Some(id) = extract_endpoint_id_param(ep, method, target) {
        targets.push(id);
    }
    if let Some(ids) = request.get("body").and_then(|b| b.get("order_ids")) {
        for id in ids
            .as_array()
            .filter(|ids| !ids.is_empty())
            .ok_or("invalid_cancel_targets")?
        {
            targets.push(id.as_str().ok_or("invalid_cancel_targets")?);
        }
    }
    let specified = request
        .get("cancel_client_order_id")
        .map(|id| {
            id.as_str()
                .filter(|id| !id.is_empty())
                .ok_or("invalid_cancel_client")
        })
        .transpose()?;
    if targets.is_empty() && ep.transport == OrderTransport::TwsProto {
        targets.push(specified.ok_or("cancel_post_encumbrance_unproven")?);
    }
    if targets.is_empty() {
        return Err("cancel_post_encumbrance_unproven");
    }
    verify_cancel_targets(view, origin, account, asset, &targets, specified, declared)
}

fn current_account_encumbrance(view: &View, origin: &str, account: &str, asset: &Asset) -> Q {
    let asset_key = view::scoped_key(asset.id());
    let start = (origin.to_owned(), account.to_owned(), String::new());
    view.open_reserves()
        .range(start..)
        .take_while(|((o, a, _), _)| o == origin && a == account)
        .filter(|(_, r)| view::scoped_key(r.asset.id()) == asset_key)
        .fold(Q::zero(), |sum, (_, r)| sum.add(&r.worst_debit))
}

fn verify_cancel_targets(
    view: &View,
    origin: &str,
    account: &str,
    asset: &Asset,
    targets: &[&str],
    specified: Option<&str>,
    declared: Option<&Q>,
) -> Result<(), &'static str> {
    let mut seen = std::collections::BTreeSet::new();
    for &id in targets {
        // At most two distinct client keys can name this obligation. A
        // native alias is usable only if its reverse binding is unique.
        let alias = view.client_order_id_for(origin, account, id).filter(|client| {
            *client != id && view.exchange_order_id_for(origin, account, client).as_deref() == Some(id)
        });
        let mut clients = std::iter::once(id).chain(alias).filter_map(|client| {
            let key = (origin.to_owned(), account.to_owned(), client.to_owned());
            view.open_reserves()
                .get(&key)
                .filter(|r| r.asset == *asset)
                .map(|r| (r.client_order_id.as_str(), r.terminal_filled_cut.is_none()))
        });
        let (client_id, active_unfilled) =
            clients.next().ok_or("cancel_post_encumbrance_unproven")?;
        if clients.next().is_some() || specified.is_some_and(|v| v != client_id && v != id) {
            return Err("cancel_target_mismatch");
        }
        // The wire and client aliases of one order name one obligation.
        if !seen.insert(client_id) {
            return Err("duplicate_cancel_target");
        }
        // An active resting reserve relieves its own debit; an own order that already reached a
        // terminal fill or closed on WS before the cancel or entry ack arrived yields zero relief
        // (`post_cancel_encumbrance == existing_enc`), still verified by `#![no_std]`
        // `exact::certificate::check_cancel_relief` so exposure can never increase.
        let relief = if active_unfilled {
            view.derived_post_cancel_encumbrance(origin, account, asset, client_id)
                .ok_or("cancel_post_encumbrance_unproven")?
        } else {
            current_account_encumbrance(view, origin, account, asset)
        };
        let post = match declared {
            Some(n) => relief.max(n),
            None => relief,
        };
        if !matches!(
            view.check_cancel_relief(origin, account, asset, &post),
            Verdict::Established { .. }
        ) {
            return Err("cancel_relief_refused");
        }
    }
    Ok(())
}

/// Never let an incomplete local message occupy the order thread. Connections that are
/// readable together advance in acceptance order; only a complete frame becomes a request.
/// One `OrderIntent` sequenced by this process that the fold has not yet taken (`seq >= cut`),
/// overlaid onto `ledger.as_folded` so consecutive orders never wait behind market frames while
/// preserving duplicate-ID, pool-funding, shard-funding, and displayed-liquidity bounds.
#[derive(Clone)]
pub struct PendingIntent {
    pub seq: u64,
    pub origin: String,
    pub account: String,
    pub client_order_id: String,
    pub asset: Asset,
    pub worst_debit: Q,
    pub listing_code: Option<String>,
    pub position: Option<(exact::schema::Side, Q)>,
    pub liquidity: Option<view::liquidity::RecordedLiquidityReservation>,
    /// True once a pre-send refusal or venue rejection proves this intent holds no live exposure
    /// (or for a zero-debit cancel). Its `client_order_id` still blocks duplicates until folded.
    pub released: bool,
    /// True once `Accepted` or `WireUncertain` was recorded, preventing any later release.
    pub acted: bool,
}

/// Apply one `Record::OrderOutcome` status to `pending` so both the live boundary and the
/// offline auditor ([`audit::Auditor`]) track pending exposure identically from the same events.
pub(crate) fn note_pending_outcome(
    pending: &mut [PendingIntent],
    origin: &str,
    account: &str,
    client_order_id: &str,
    status: DispatchStatus,
) {
    for intent in pending {
        if intent.origin == origin
            && intent.account == account
            && intent.client_order_id == client_order_id
        {
            match status {
                DispatchStatus::Accepted | DispatchStatus::WireUncertain => {
                    intent.acted = true;
                    intent.released = false;
                }
                DispatchStatus::PreSendRefused | DispatchStatus::VenueRejected => {
                    if !intent.acted {
                        intent.released = true;
                    }
                }
            }
        }
    }
}

pub use intake::guards::GuardBreach;
use intake::guards::{GuardBook, Guarded};

/// Sender half of [`guard_channel`]: pushes a [`GuardBreach`] and wakes the order boundary poll
/// loop immediately.
#[derive(Clone)]
pub struct GuardSender {
    tx: mpsc::Sender<GuardBreach>,
    wake: WakeHandle,
}

impl GuardSender {
    /// Deliver `breach` to the order boundary and wake its poll loop immediately.
    pub fn send(&self, breach: GuardBreach) -> Result<(), GuardBreach> {
        self.tx.send(breach).map_err(|err| err.0)?;
        let _ = self.wake.wake();
        Ok(())
    }
}

/// Receiver half of [`guard_channel`] handed to [`serve_order_boundary`].
pub struct GuardChannel {
    poll: WakeablePoll,
    wake: WakeHandle,
    rx: mpsc::Receiver<GuardBreach>,
}

/// Create a paired [`GuardSender`] and [`GuardChannel`] sharing one [`WakeablePoll`] wakeup so
/// market-lane guard breaches preempt socket waits in microseconds.
pub fn guard_channel() -> io::Result<(GuardSender, GuardChannel)> {
    let (poll, wake) = WakeablePoll::new()?;
    let (tx, rx) = mpsc::channel();
    Ok((
        GuardSender {
            tx,
            wake: wake.clone(),
        },
        GuardChannel { poll, wake, rx },
    ))
}

type LiveOrderKey = (String, String, String);

enum CachedOrderState {
    /// HTTP enter request is in flight awaiting its 2xx reply containing the venue order ID.
    PendingAck {
        /// `Some(breach_cut)` when a [`GuardBreach`] arrived before HTTP 2xx returned.
        cancel_on_ack: Option<u64>,
    },
    /// Venue order ID is known (hydrated from HTTP 2xx reply or allocated pre-write on TWS).
    Ready {
        venue_order_id: String,
        ack_seq: u64,
        tws_order_id: Option<i32>,
    },
}

struct CachedLiveOrder {
    origin: String,
    account: String,
    client_order_id: String,
    asset: String,
    listing_code: Option<String>,
    host: String,
    endpoint: OrderEndpointConfig,
    /// Precompiled direct-byte cancel template built once at enter time so guard cancels never
    /// parse venue cancel JSON templates on the hot path.
    cancel_template: Option<CancelTemplate>,
    enter_intent_seq: u64,
    broker_client: Option<u32>,
    state: CachedOrderState,
}

/// Extract a non-empty string order ID from an HTTP 2xx JSON reply body along the venue's
/// declared `reply_order_id_path` (e.g. `["order_id"]`, `["id"]`,
/// `["success_response", "order_id"]`).
fn extract_reply_order_id(body: &[u8], path: &[String]) -> Option<String> {
    if path.is_empty() {
        return None;
    }
    let Ok(parsed) = serde_json::from_slice::<Value>(body) else {
        return None;
    };
    let mut cur = &parsed;
    for segment in path {
        cur = cur.get(segment.as_str())?;
    }
    cur.as_str()
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
}

/// Optional Plane 2 / Plane 3 handles used by [`serve_order_boundary_with_planes`] when
/// admitting orders strictly on Plane 1 Custody (`Ledger::as_custody`).
#[derive(Clone, Default)]
pub struct PlaneBoundaryConfig {
    pub(crate) warmup: Arc<Warmup>,
    pub(crate) grants: crate::decisions::grants::Shared,
    /// Mode-`0600` Plane 3 `catalog` Unix socket path (`<tape_dir>/catalog`) for standalone
    /// custody drills without an in-process catalog fold.
    pub catalog_socket: Option<PathBuf>,
    /// In-process Plane 1 catalog fold (`Applier::Exact`) used by live capture to extract
    /// listing pins locally in microseconds with zero external `semarb-catalog` RPC.
    pub catalog_ledger: Option<Ledger>,
    /// Plane 2 shared-memory book cells file (`<ring>.cells`, `tape::shm::cells::CellsReader`)
    /// for taking-order displayed-liquidity verification when `folded.market.is_apart()`.
    pub cells_path: Option<PathBuf>,
    /// In-process EXEC guard reactor channel delivering `GrantTrigger`s directly into `OrderInbox`.
    pub(crate) local_orders: Option<Arc<std::sync::Mutex<Option<reactor::Inbox>>>>,
}

/// A contingent child order parked inside `capture::orders` until its parent IOC
/// order reaches a confirmed terminal outcome on custody or transport.
struct ParkedContingent {
    pending: PendingSubmission,
    deadline_monotonic_ns: u64,
}

// classified(measured_machine): bounded recent parent-outcome cache for out-of-order child arrivals
const COMPLETED_PARENT_CACHE_LIMIT: usize = 1024;

#[derive(Default)]
struct OrderInbox {
    grants: crate::decisions::grants::Shared,
    broker: broker::Pool,
    partial: Vec<Incoming>,
    complete: VecDeque<PendingSubmission>,
    // FIFO orders already classified since the last incoming or resumed
    // submission. Record listeners use only the unclassified queue.
    entries: VecDeque<PendingSubmission>,
    deferred: Vec<(Instant, Priority, PendingSubmission)>,
    limit: usize,
    connecting: Vec<(Instant, String, Purpose, PendingSubmission)>,
    pending_intents: Vec<PendingIntent>,
    /// Boundary-local cancel cache for live resting orders entered by this boundary, enabling
    /// zero-fold-read guard cancels.
    live_cancels: BTreeMap<LiveOrderKey, CachedLiveOrder>,
    reserve_cursor: view::state::ReserveCursor,
    /// Breached cached orders ready to cancel immediately (or waiting for a cancel socket /
    /// rate-governor permit without touching the fold).
    pending_guard_cancels: VecDeque<(Option<Instant>, CachedLiveOrder)>,
    /// Contingent child orders parked until their parent IOC confirms on custody.
    contingent_children: BTreeMap<(String, String), Vec<ParkedContingent>>,
    /// Bounded cache of recently resolved parent IOCs for out-of-order child arrivals.
    completed_parents: BTreeMap<(String, String), view::ParentFillOutcome>,
    completed_parent_order: VecDeque<(String, String)>,
    /// Triggered contingent children ready to enter admission immediately with confirmed fill qty.
    ready_contingent: VecDeque<(PendingSubmission, Q)>,
    /// Highest `reading.cut` stamped by this boundary so far, preserving monotone replay cuts.
    last_reading_cut: u64,
    last_custody_cut: u64,
    /// Deduplicated asynchronous catalog acquisition, independent of cancellation.
    catalog: Option<pins::Lane>,
    /// Plane 2 shared-memory book cells path + reader for lock-free taking-order depth checks.
    cells_path: Option<PathBuf>,
    cells: Option<exercise::Reader>,
    cell_scratch: tape::shm::cells::CellRead,
    /// Reusable target URL buffer for zero-allocation hot guard-cancel rendering.
    cancel_target_buf: String,
    /// Reusable wire JSON body buffer for zero-allocation hot guard-cancel rendering.
    cancel_body_buf: Vec<u8>,
    /// In-process trigger submissions delivered directly by EXEC's `orders-reactor` thread.
    local_rx: Option<mpsc::Receiver<PendingSubmission>>,
}

/// One incremental listener implementation for both independent lanes.
/// Incomplete forecast payloads cannot block another client, including
/// the decision writer on which actual order dispatch depends.
pub(crate) fn serve_records(
    listener: Submissions,
    stop: &StopSignal,
    mut process: impl FnMut(PendingSubmission),
) -> io::Result<()> {
    let (poll, wake) = WakeablePoll::new()?;
    let _stop = stop.register_wake(wake);
    let mut inbox = OrderInbox {
        limit: usize::try_from(crate::raise_nofile_limit() / 3).map_err(io::Error::other)?,
        ..OrderInbox::default()
    };
    while !stop.is_stopped() {
        if let Some(request) = inbox.complete.pop_front() {
            process(request);
        } else {
            inbox.wait(&listener, &poll, false)?;
        }
    }
    Ok(())
}

impl OrderInbox {
    fn cells_reader(&mut self) -> Option<exercise::Reader> {
        if self.cells.is_none() {
            let Ok(reader) = tape::shm::cells::CellsReader::open(self.cells_path.as_ref()?) else {
                return None;
            };
            self.cells = Some(Arc::new(std::sync::Mutex::new(reader)));
        }
        self.cells.clone()
    }

    /// Lock-free read of `(slot, CellRead)` from Plane 2's shared-memory book cells file
    /// (`tape::shm::cells::CellsReader`) for taking-order depth verification.
    fn read_shm_cell(
        &mut self,
        origin: &str,
        listing: &exact::name::Agreement,
        run_id: u64,
    ) -> Option<(u32, tape::shm::cells::CellRead, tape::shm::cells::PreparedBook)> {
        let cells = self.cells_reader()?;
        let Ok(mut reader) = cells.try_lock() else { return None };
        if reader.run() != run_id || !reader.current() {
            self.cells = None;
            return None;
        }
        let slot = reader.slot(origin, listing.id().registry(), listing.id().code())?;
        if !reader.read(slot, &mut self.cell_scratch) {
            return None;
        }
        let image = &self.cell_scratch;
        let owner = reader.slot(origin, b"", b"")?;
        let book = reader.prepare_book(slot, owner, image.epoch, image.seq)?;
        Some((slot, image.clone(), book))
    }

    fn next_order(&mut self) -> Option<PendingSubmission> {
        while let Some(request) = self.complete.pop_front() {
            if cancels(&request, &self.grants) {
                return Some(request);
            }
            self.entries.push_back(request);
        }
        self.entries.pop_front()
    }

    fn resolve_parent(
        &mut self,
        key: (String, String),
        outcome: view::ParentFillOutcome,
        book: &crate::applier::ContingentBook,
    ) {
        // Never downgrade a confirmed terminal fill back to a non-terminal transport outcome.
        let keep = !matches!(
            self.completed_parents.get(&key),
            Some(view::ParentFillOutcome::Terminal { .. })
        ) || matches!(outcome, view::ParentFillOutcome::Terminal { .. });
        if keep {
            if !self.completed_parents.contains_key(&key) {
                self.completed_parent_order.push_back(key.clone());
                while self.completed_parent_order.len() > COMPLETED_PARENT_CACHE_LIMIT {
                    if let Some(old) = self.completed_parent_order.pop_front() {
                        self.completed_parents.remove(&old);
                    }
                }
            }
            self.completed_parents.insert(key.clone(), outcome.clone());
        }
        book.unwatch(&key.0, &key.1);
        let Some(children) = self.contingent_children.remove(&key) else {
            return;
        };
        for child in children {
            match &outcome {
                view::ParentFillOutcome::Rejected => {
                    let _ = child.pending.reply(false, "contingent_parent_rejected");
                }
                view::ParentFillOutcome::Uncertain => {
                    let _ = child.pending.reply(false, "contingent_parent_uncertain");
                }
                view::ParentFillOutcome::Terminal { filled } if !filled.is_positive() => {
                    let _ = child.pending.reply(false, "contingent_parent_unfilled");
                }
                view::ParentFillOutcome::Terminal { filled } => {
                    self.ready_contingent.push_back((child.pending, filled.clone()));
                }
            }
        }
    }

    fn expire_contingent(&mut self, book: &crate::applier::ContingentBook) {
        if self.contingent_children.is_empty() {
            return;
        }
        let now_mono = clock::now().monotonic_ns;
        let mut empty = Vec::new();
        for (key, children) in &mut self.contingent_children {
            let mut kept = Vec::new();
            for child in std::mem::take(children) {
                if now_mono >= child.deadline_monotonic_ns {
                    let _ = child.pending.reply(false, "contingent_deadline_expired");
                } else {
                    kept.push(child);
                }
            }
            *children = kept;
            if children.is_empty() {
                empty.push(key.clone());
            }
        }
        for key in empty {
            self.contingent_children.remove(&key);
            book.unwatch(&key.0, &key.1);
        }
    }

    fn payload_bytes(&self) -> usize {
        self.complete
            .iter()
            .chain(self.entries.iter())
            .chain(self.deferred.iter().map(|v| &v.2))
            .chain(self.connecting.iter().map(|v| &v.3))
            .chain(self.broker.waiting.iter().map(|v| &v.2))
            .chain(self.contingent_children.values().flatten().map(|c| &c.pending))
            .chain(self.ready_contingent.iter().map(|(p, _)| p))
            .map(|p| p.payload.len())
            .sum::<usize>()
    }
    fn advance(&mut self, incoming: Incoming, retained: &mut usize) {
        *retained -= incoming.payload_bytes();
        match incoming.advance() {
            Ok(Progress::Complete(req))
                if *retained + req.payload.len() <= tape::record::MAX_ENVELOPE_BYTES =>
            {
                *retained += req.payload.len();
                self.complete.push_back(req);
            }
            Ok(Progress::Partial(peer))
                if *retained + peer.payload_bytes() <= tape::record::MAX_ENVELOPE_BYTES =>
            {
                *retained += peer.payload_bytes();
                self.partial.push(peer);
            }
            Ok(Progress::Complete(req)) => {
                let _ = req.reply(false, "submission_overload");
            }
            Ok(Progress::Partial(peer)) => peer.reject("submission_overload"),
            Err(err) => eprintln!("capture: incomplete submission: {err}"),
        }
    }

    fn drain_local(&mut self) {
        if let Some(rx) = self.local_rx.as_ref() {
            while let Ok(submission) = rx.try_recv() {
                self.complete.push_back(submission);
            }
        }
    }

    fn wait(&mut self, listener: &Submissions, poll: &WakeablePoll, fast_semgen: bool) -> io::Result<()> {
        self.drain_local();
        let now = Instant::now();
        let base_idle = if fast_semgen {
            // classified(measured_machine): 1 ms SHM SemGen poll ceiling while resting orders carry relational guards
            Duration::from_millis(1)
        } else {
            // classified(measured_machine): fallback poll cadence when waking on timer deadlines
            Duration::from_millis(20)
        };
        let mut idle = base_idle.min(self.broker.idle(now));
        for t in self.connecting.iter().map(|v| v.0) {
            idle = match t.checked_duration_since(now) {
                Some(rem) => idle.min(rem),
                None => Duration::ZERO,
            };
        }
        for (ready_at, _) in &self.pending_guard_cancels {
            if let Some(at) = ready_at {
                idle = match at.checked_duration_since(now) {
                    Some(rem) => idle.min(rem),
                    None => Duration::ZERO,
                };
            }
        }
        self.deferred.sort_by_key(|(_, priority, _)| *priority);
        for (at, p, req) in std::mem::take(&mut self.deferred) {
            if at <= now {
                self.complete.push_back(req);
            } else {
                idle = idle.min(at - now);
                self.deferred.push((at, p, req));
            }
        }
        if !self.contingent_children.is_empty() {
            let now_mono = clock::now().monotonic_ns;
            for child in self.contingent_children.values().flatten() {
                match child.deadline_monotonic_ns.checked_sub(now_mono) {
                    Some(rem) => idle = idle.min(Duration::from_nanos(rem)),
                    None => idle = Duration::ZERO,
                }
            }
        }
        if !self.complete.is_empty()
            || !self.entries.is_empty()
            || !self.ready_contingent.is_empty()
        {
            idle = Duration::ZERO;
        }
        let mut retained = self.payload_bytes()
            + self
                .partial
                .iter()
                .map(Incoming::payload_bytes)
                .sum::<usize>();
        let accept = if self.partial.is_empty() && self.broker.live.is_empty() {
            let ready = poll.wait(listener, Some(idle))?;
            if ready.socket_hangup_or_err || ready.wake_closed {
                return Err(io::Error::other("order-boundary poll closed"));
            }
            ready.socket_readable
        } else {
            let now = Instant::now();
            let mut wait = idle;
            let mut fds = Vec::with_capacity(1 + self.partial.len());
            fds.push(listener.as_fd());
            for peer in &self.partial {
                fds.push(peer.as_fd());
                wait = match peer.expires().checked_duration_since(now) {
                    Some(rem) => wait.min(rem),
                    None => Duration::ZERO,
                };
            }
            fds.extend(self.broker.live.values().map(|sess| sess.conn.as_fd()));
            let (ready, _) = poll.wait_many(&fds, wait)?;
            let mut ready = ready.into_iter().peekable();
            let accept = ready.next_if_eq(&0).is_some();
            let now = Instant::now();
            for (i, peer) in std::mem::take(&mut self.partial).into_iter().enumerate() {
                if ready.next_if_eq(&(i + 1)).is_some() || now >= peer.expires() {
                    self.advance(peer, &mut retained);
                } else {
                    self.partial.push(peer);
                }
            }
            accept
        };
        if accept {
            match listener.try_begin() {
                Ok(Some(peer)) => {
                    if self.complete.len()
                        + self.entries.len()
                        + self.partial.len()
                        + self.deferred.len()
                        + self.connecting.len()
                        + self.broker.submit_count()
                        >= self.limit
                    {
                        peer.reject("submission_overload");
                    } else {
                        self.advance(peer, &mut retained);
                    }
                }
                Ok(None) => {}
                Err(err)
                    if matches!(
                        err.kind(),
                        io::ErrorKind::Interrupted
                            | io::ErrorKind::ConnectionAborted
                            | io::ErrorKind::ConnectionReset
                    ) => {}
                Err(err) => return Err(err),
            }
        }
        self.drain_local();
        Ok(())
    }

    fn on_guard_breach(&mut self, breach: GuardBreach) {
        let key = (breach.origin, breach.account, breach.client_order_id);
        let Some(mut entry) = self.live_cancels.remove(&key) else {
            return;
        };
        match &mut entry.state {
            CachedOrderState::PendingAck { cancel_on_ack } => {
                *cancel_on_ack = Some(breach.cut);
                self.live_cancels.insert(key, entry);
            }
            CachedOrderState::Ready { .. } => {
                self.pending_guard_cancels.push_back((None, entry));
            }
        }
    }

    fn on_dispatch_finished(
        &mut self,
        finished: DispatchFinished,
        venue_id: Option<String>,
        guard_book: &GuardBook,
        contingent_book: &crate::applier::ContingentBook,
    ) {
        if !finished.is_cancel {
            match finished.status {
                DispatchStatus::PreSendRefused | DispatchStatus::VenueRejected => {
                    self.resolve_parent(
                        (finished.origin.clone(), finished.client_order_id.clone()),
                        view::ParentFillOutcome::Rejected,
                        contingent_book,
                    );
                }
                DispatchStatus::WireUncertain => {
                    self.resolve_parent(
                        (finished.origin.clone(), finished.client_order_id.clone()),
                        view::ParentFillOutcome::Uncertain,
                        contingent_book,
                    );
                }
                DispatchStatus::Accepted => {}
            }
        }
        if finished.is_cancel {
            if finished.status == DispatchStatus::Accepted {
                if let Some(target_client) = finished.cancel_target_client {
                    guard_book.release(&finished.origin, &target_client);
                    self.live_cancels
                        .remove(&(finished.origin, finished.account, target_client));
                }
            }
            return;
        }
        let key = (finished.origin, finished.account, finished.client_order_id);
        let Some(mut entry) = self.live_cancels.remove(&key) else {
            return;
        };
        if finished.status == DispatchStatus::WireUncertain {
            // Neither a transport failure nor an unreadable acknowledgement retires a
            // quote. Preserve a breach that raced the reply until identity is resolved.
            self.live_cancels.insert(key, entry);
            return;
        }
        if finished.status != DispatchStatus::Accepted {
            guard_book.release(&key.0, &key.2);
            return;
        }
        match entry.state {
            CachedOrderState::PendingAck { cancel_on_ack } => {
                let Some(venue_order_id) = venue_id else {
                    self.live_cancels.insert(key, entry);
                    return;
                };
                let mut ack_seq = entry.enter_intent_seq;
                if let Some(seq) = finished.ack_seq {
                    ack_seq = seq;
                }
                entry.state = CachedOrderState::Ready {
                    venue_order_id,
                    ack_seq,
                    tws_order_id: None,
                };
                if cancel_on_ack.is_some() {
                    guard_book.release(&key.0, &key.2);
                    self.pending_guard_cancels.push_back((None, entry));
                } else {
                    self.live_cancels.insert(key, entry);
                }
            }
            CachedOrderState::Ready { .. } => {
                self.live_cancels.insert(key, entry);
            }
        }
    }
}

/// Serve order submissions on a mode-0600 Unix socket until `stop`: admit each against the world
/// state `ledger` reads, write its intent, and dispatch it over the venue's declared
/// [`OrderTransport`] (`http1_tls` or `tws_proto`). When `guards` is provided, market-lane
/// [`GuardBreach`] signals preempt socket work and cancel cached live orders with zero fold read.
#[allow(clippy::too_many_arguments)]
pub fn serve_order_boundary(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    ledger: Ledger,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    host_overrides: BTreeMap<String, String>,
    tws_cfg: Option<TwsConfig>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
    run_id: u64,
    guards: Option<GuardChannel>,
    codecs: Arc<codec::Codecs>,
) {
    serve_order_boundary_with_planes(
        submissions,
        writer,
        ledger,
        creds,
        trust,
        host_overrides,
        tws_cfg,
        governor,
        stop,
        run_id,
        guards,
        PlaneBoundaryConfig::default(),
        codecs,
    );
}

/// The boundary consumes prepared custody rights locally. A direct order reads custody
/// overlaid with `pending_intents`. Preparation and account adoption establish
/// the required catalog pins before exercise. Admission checks taking-
/// order displayed liquidity directly against Plane 2's shared-memory book cells
/// (`planes.cells_path`). Resting `post_only` orders need no book read and `GuardBreach` cancels
/// fire directly from the boundary-local cache with zero fold read.
#[allow(clippy::too_many_arguments)]
pub fn serve_order_boundary_with_planes(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    ledger: Ledger,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    host_overrides: BTreeMap<String, String>,
    tws_cfg: Option<TwsConfig>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
    run_id: u64,
    guards: Option<GuardChannel>,
    planes: PlaneBoundaryConfig,
    codecs: Arc<codec::Codecs>,
) {
    if ledger.reservations.set(Arc::clone(&planes.grants)).is_err() {
        stop.trigger("duplicate_order_boundary");
        return;
    }
    let (poll, wake, guard_rx) = match guards {
        Some(ch) => (ch.poll, ch.wake, Some(ch.rx)),
        None => match WakeablePoll::new() {
            Ok((poll, wake)) => (poll, wake, None),
            Err(err) => {
                eprintln!("capture: order-boundary poll: {err}");
                stop.trigger("order_boundary_poll_failed");
                return;
            }
        },
    };
    let _wake = stop.register_wake(wake.clone());
    let local_rx = planes
        .local_orders
        .as_ref()
        .and_then(|slot| match slot.lock() {
            Ok(mut guard) => guard.take(),
            Err(_) => None,
        })
        .map(|inbox| {
            inbox.attach_wake(wake.clone());
            inbox.rx
        });
    let guard_wake = wake.clone();
    ledger.guards().set_wake(Box::new(move || {
        let _ = guard_wake.wake();
    }));
    let contingent_wake = wake.clone();
    ledger.contingent().set_wake(Box::new(move || {
        let _ = contingent_wake.wake();
    }));
    let lane_guard_rx = ledger.take_guard_breaches();
    ledger.guards().attach_semgen(tape::shm::semgen::path_for_tape(&writer.dir()));
    let parent_outcomes_rx = ledger.take_parent_outcomes();
    // The origins the standing word acts on, each with the order endpoint its venue declares
    // now, read once the fold holds everything sequenced before this thread started.
    let now = utc_from_wall_ns(clock::now().wall_ns);
    let acting = ledger.view_now(move |view| {
        view.word()
            .into_iter()
            .flat_map(|w| w.acting.iter())
            .map(|origin| {
                (
                    origin.clone(),
                    view.order_endpoint_config(origin, &now).cloned(),
                )
            })
            .collect::<Vec<_>>()
    });
    let Ok(acting) = acting else {
        stop.trigger("order_boundary_ledger_ended");
        return;
    };
    let slots = match http::capacity(&governor, acting.iter().map(|(origin, _)| origin)) {
        Ok(n) => n,
        Err(err) => {
            eprintln!("capture: {err}");
            stop.trigger("order_capacity_failed");
            return;
        }
    };
    let mut lane = match http::Lane::spawn(slots, wake.clone(), Arc::clone(&governor), stop.clone())
    {
        Ok(l) => l,
        Err(err) => {
            eprintln!("capture: {err}");
            stop.trigger("http_responder_launch_failed");
            return;
        }
    };
    let broker_wake = wake.clone();
    let wal_worker = match WalWorker::spawn(Arc::clone(&writer), wake.clone()) {
        Ok(worker) => worker,
        Err(err) => {
            eprintln!("capture: {err}");
            stop.trigger("wal_worker_launch_failed");
            lane.join(&stop);
            return;
        }
    };
    let mut http_pool = match OrderHttpPool::open(
        &acting,
        planes.warmup,
        &host_overrides,
        &creds,
        trust.clone(),
        stop.clone(),
        wake,
    ) {
        Ok(pool) => pool,
        Err(err) => {
            eprintln!("capture: order connector: {err}");
            stop.trigger("order_connector_failed");
            lane.join(&stop);
            return;
        }
    };
    let limit = if slots == 0 {
        usize::try_from(crate::raise_nofile_limit() / 3).expect("host descriptor count")
    } else {
        slots
    };
    let lane_source = planes
        .catalog_ledger
        .map(pins::LaneSource::Local)
        .or_else(|| planes.catalog_socket.map(pins::LaneSource::Remote));
    let catalog = match lane_source.map(|source| {
        pins::Lane::open(source, writer.clone(), ledger.clone(), stop.clone(), broker_wake.clone(), limit)
    }).transpose() {
        Ok(lane) => lane,
        Err(err) => {
            eprintln!("capture: catalog worker: {err}");
            stop.trigger("catalog_worker_launch_failed");
            lane.join(&stop);
            return;
        }
    };
    let mut inbox = OrderInbox {
        grants: planes.grants,
        limit,
        catalog,
        cells_path: planes.cells_path,
        local_rx,
        ..OrderInbox::default()
    };
    loop {
        inbox.drain_local();
        while let Some((dispatch, done)) = lane.next() {
            if let Some((conn, guard)) = done.idle {
                http_pool.put_back(&dispatch.origin, &dispatch.host, dispatch.port, conn, guard);
            }
            let (result, venue_id, clock) = match done.result {
                Ok(response) => {
                    let (res, body) = http_dispatch(response, &dispatch, &codecs);
                    (res, body, Some(done.received_ns))
                }
                Err(e) => (uncertain(&e.to_string()), None, None),
            };
            let finished = dispatch.finish(
                result,
                clock,
                &writer,
                &stop,
                &ledger,
                &mut inbox.pending_intents,
            );
            inbox.on_dispatch_finished(finished, venue_id, ledger.guards(), ledger.contingent());
        }
        if stop.is_stopped() {
            break;
        }
        inbox.broker.collect(&mut inbox.complete);
        let broker_done = inbox.broker.service(&writer, &stop);
        for (dispatch, result, time) in broker_done {
            let finished = dispatch.finish(
                result,
                time,
                &writer,
                &stop,
                &ledger,
                &mut inbox.pending_intents,
            );
            inbox.on_dispatch_finished(finished, None, ledger.guards(), ledger.contingent());
        }
        if stop.is_stopped() {
            break;
        }
        http_pool.collect();
        wal_worker.drain_completed(
            &ledger, &writer, &creds, &governor, &stop, run_id, &mut lane, &mut inbox,
        );
        if stop.is_stopped() {
            break;
        }
        if let Some(rx) = parent_outcomes_rx.as_ref() {
            while let Ok(note) = rx.try_recv() {
                inbox.last_custody_cut = inbox.last_custody_cut.max(note.cut);
                inbox.resolve_parent(
                    (note.origin, note.client_order_id),
                    note.outcome,
                    ledger.contingent(),
                );
            }
        }
        inbox.expire_contingent(ledger.contingent());
        let now_wall = clock::now().wall_ns;
        ledger.guards().check_wall_clock(now_wall, inbox.last_custody_cut);
        ledger.guards().check_semgen(now_wall, inbox.last_custody_cut);
        if let Some(rx) = lane_guard_rx.as_ref() {
            while let Ok(breach) = rx.try_recv() {
                inbox.on_guard_breach(breach);
            }
        }
        if let Some(rx) = guard_rx.as_ref() {
            while let Ok(breach) = rx.try_recv() {
                inbox.on_guard_breach(breach);
            }
        }
        drain_guard_cancels(
            &writer,
            &creds,
            &mut http_pool,
            &governor,
            &stop,
            run_id,
            &mut lane,
            &mut inbox,
            &ledger,
        );
        if stop.is_stopped() {
            break;
        }
        for (end, origin, purpose, req) in std::mem::take(&mut inbox.connecting) {
            if http_pool.waiting(&origin, purpose) && Instant::now() < end {
                inbox.connecting.push((end, origin, purpose, req));
            } else if purpose == Purpose::Cancel {
                inbox.complete.push_front(req);
            } else {
                inbox.complete.push_back(req);
            }
        }
        if let Some(catalog) = &mut inbox.catalog {
            if let Err(reason) = catalog.collect() {
                stop.trigger(reason);
                break;
            }
        }
        // Triggered contingent hedges preempt ordinary queued entries so they
        // leave the NIC within microseconds of parent fill confirmation.
        // When multiple ready triggers sit in the queue (e.g. a 66-order decision
        // wave from `orders-reactor`), stage their WAL intents and group-commit
        // them in ONE single `sync_data()` barrier before fanning out concurrently
        // onto the async non-blocking `http::Lane`.
        let next_work = if let Some((pending, filled)) = inbox.ready_contingent.pop_front() {
            Some((pending, Some(filled)))
        } else {
            inbox.next_order().map(|pending| (pending, None))
        };
        let Some((first_pending, first_filled)) = next_work else {
            if let Some(catalog) = &mut inbox.catalog {
                if let Err(reason) = catalog.adopt(&ledger) {
                    stop.trigger(reason);
                    break;
                }
            }
            if let Err(err) = inbox.wait(&submissions, &poll, ledger.guards().has_semgen_guards()) {
                eprintln!("capture: order-boundary poll: {err}");
                stop.trigger("order_boundary_poll_failed");
                break;
            }
            continue;
        };
        // classified(measured_machine): bound single WAL group-commit burst so guard cancels stay sub-ms
        const MAX_WAL_BATCH: usize = 64;
        let mut staged_wal: Vec<StagedWal> = Vec::new();
        let mut burst = vec![(first_pending, first_filled)];
        inbox.drain_local();
        while burst.len() < MAX_WAL_BATCH {
            let more = if let Some((pending, filled)) = inbox.ready_contingent.pop_front() {
                Some((pending, Some(filled)))
            } else {
                inbox.next_order().map(|pending| (pending, None))
            };
            match more {
                Some(item) => burst.push(item),
                None => break,
            }
        }
        for (pending, contingent_filled) in burst {
            let mut refresh = None;
            handle_order(
                pending, &ledger, &writer, &creds, &host_overrides, tws_cfg.as_ref(),
                &broker_wake, &mut http_pool, &governor, &stop, run_id, &mut lane,
                &mut inbox, None, contingent_filled, &mut refresh, Some(&mut staged_wal),
                &wal_worker,
            );
            if let Some((pending, prior, filled)) = refresh {
                // Hand off any staged decision entries asynchronously before re-admitting a direct order.
                wal_worker.submit_batch(std::mem::take(&mut staged_wal));
                let mut second_refresh = None;
                handle_order(
                    pending, &ledger, &writer, &creds, &host_overrides, tws_cfg.as_ref(),
                    &broker_wake, &mut http_pool, &governor, &stop, run_id, &mut lane,
                    &mut inbox, Some(prior), filled, &mut second_refresh, Some(&mut staged_wal),
                    &wal_worker,
                );
            }
        }
        wal_worker.submit_batch(staged_wal);
    }
    wal_worker.shutdown(
        &ledger, &writer, &creds, &governor, &stop, run_id, &mut lane, &mut inbox,
    );
    for dispatch in inbox.broker.drain() {
        let _ = dispatch.finish(
            uncertain("stopped before TWS reply"),
            None,
            &writer,
            &stop,
            &ledger,
            &mut inbox.pending_intents,
        );
    }
    lane.join(&stop);
    while let Some((dispatch, done)) = lane.next() {
        let (result, clock) = match done.result {
            Ok(response) => (
                http_dispatch(response, &dispatch, &codecs).0,
                Some(done.received_ns),
            ),
            Err(e) => (uncertain(&e.to_string()), None),
        };
        let _ = dispatch.finish(
            result,
            clock,
            &writer,
            &stop,
            &ledger,
            &mut inbox.pending_intents,
        );
    }
    for (_, dispatch) in lane.outstanding {
        let _ = dispatch.finish(
            uncertain("stopped before complete HTTP reply"),
            None,
            &writer,
            &stop,
            &ledger,
            &mut inbox.pending_intents,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn record_outcome(
    writer: &TapeWriter,
    stop: &StopSignal,
    client_order_id: &str,
    origin: &str,
    account: &str,
    status: DispatchStatus,
    detail: &str,
    pending_intents: &mut [PendingIntent],
) -> Option<tape::record::Envelope> {
    let outcome = match writer.append_durable(Record::OrderOutcome {
        client_order_id: client_order_id.to_owned(),
        origin: origin.to_owned(),
        account: account.to_owned(),
        status,
        detail: detail.to_owned(),
    }) {
        Ok(env) => Some(env),
        Err(err) => {
            eprintln!("capture: durable Record::OrderOutcome failed: {err}");
            stop.trigger("wal_fsync_failed");
            None
        }
    };
    note_pending_outcome(pending_intents, origin, account, client_order_id, status);
    outcome
}

#[allow(clippy::too_many_arguments)]
fn refuse_pre_send(
    pending: PendingSubmission,
    writer: &TapeWriter,
    stop: &StopSignal,
    client_order_id: &str,
    origin: &str,
    account: &str,
    reason: &str,
    pending_intents: &mut [PendingIntent],
) {
    let _ = record_outcome(
        writer,
        stop,
        client_order_id,
        origin,
        account,
        DispatchStatus::PreSendRefused,
        reason,
        pending_intents,
    );
    let _ = pending.reply(false, reason);
}

/// What the order thread holds that the world state does not: its clocks at the moment it asks,
/// the host its deployment pins for the origin, the account its credential is for, and the
/// broker sessions it has open.
#[derive(Clone, Debug, Default)]
pub struct Local {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
    /// The operator's pinned host for this origin, when the deployment names one.
    pub host: Option<Arc<str>>,
    /// The account this process holds a credential for at this origin; empty when it holds none.
    pub credential_account: Arc<str>,
    /// Whether this process holds a credential for this origin.
    pub credentialed: bool,
    /// Open broker sessions by host: the managed account and client id each one authenticated as.
    pub sessions: Arc<BTreeMap<String, (String, u32)>>,
}

impl Local {
    fn deployment(origin: &str, hosts: &BTreeMap<String, String>, creds: &Credentials) -> Self {
        Self {
            host: hosts.get(origin).map(|host| Arc::from(host.as_str())),
            credential_account: Arc::from(creds.account_id(origin)),
            credentialed: creds.get(origin).is_some(),
            ..Self::default()
        }
    }
}

/// An order the world state admits, with what the dispatch needs from that reading.
#[derive(Clone)]
pub struct Admitted {
    /// The cut of the world state this admission was read at.
    pub cut: u64,
    /// Nanoseconds from `Local::monotonic_ns` to the order's deadline.
    pub remaining_ns: u64,
    pub method: String,
    pub target: String,
    pub worst_debit: String,
    pub worst_loss: String,
    pub asset: String,
    pub deadline_monotonic_ns: u64,
    pub account: String,
    pub endpoint: OrderEndpointConfig,
    pub host: String,
    pub cancel: bool,
    pub effective_debit: Q,
    pub listing_code: Option<String>,
    pub position: Option<(exact::schema::Side, Q)>,
    pub liquidity: Option<intake::liquidity::CheckedLiquidity>,
    /// Plane 2 shared-memory cell witness recorded when a taking order verified depth from
    /// `tape::shm::cells::CellsReader` on a Plane 1 Custody fold (`Market::apart()`).
    pub cell_witness: Option<intake::liquidity::CellWitness>,
    /// For a broker cancel on an open session: the broker's own id for the order, when the
    /// world state holds one. `None` while no session to the host is open.
    pub broker_cancel: Option<Option<String>>,
}

/// Why an order is not admitted. With `account`, the refusal is written to the tape as the
/// order's outcome; without, the request never named an order this account could own.
#[derive(Debug, PartialEq, Eq)]
pub struct Refusal {
    pub account: Option<String>,
    pub reason: String,
}

impl Refusal {
    fn reply(reason: impl Into<String>) -> Self {
        Self {
            account: None,
            reason: reason.into(),
        }
    }
    fn recorded(account: &str, reason: impl Into<String>) -> Self {
        Self {
            account: Some(account.to_owned()),
            reason: reason.into(),
        }
    }
}

/// Whether `origin` takes a new order on `listing`: not where its newest lifecycle record there
/// (`View::lifecycle`) says the listing is halted, closed or finalized. That record is the
/// witness, by its cut. A listing whose venue has said nothing of its life, or last said it was
/// created, activated, resumed or subject to a corporate action, takes orders as its terms allow.
fn listing_trades(view: &View, origin: &str, listing: &exact::name::Agreement) -> Result<(), String> {
    // A determination may arrive without a lifecycle message. As in menu
    // eligibility, it closes entry on this contract even on a fresh grant.
    if view.payout_fix(listing).is_some() {
        return Err("listing_determined".to_owned());
    }
    let Some(record) = view.lifecycle(origin, listing) else {
        return Ok(());
    };
    let ended = match record.kind {
        view::LifecycleKind::Halted => "halted",
        view::LifecycleKind::Closed => "closed",
        view::LifecycleKind::Finalized => "finalized",
        view::LifecycleKind::Created
        | view::LifecycleKind::Activated
        | view::LifecycleKind::Resumed
        | view::LifecycleKind::CorporateAction => return Ok(()),
    };
    Err(format!("listing_{ended} at {}", record.cut))
}

/// Whether `host` is one the venue's own capital-environment term names as production: the
/// law this run declared for `origin`, read as it stands in the world state. An order goes to
/// no other host. That the account is live there is not asked here; it is what funding asks,
/// which needs the venue's balance for the account delivered in this run.
fn production_destination(view: &View, origin: &str, host: &str) -> bool {
    let Some((_, law)) = view
        .current_utc()
        .and_then(|at| view.capital_environment_term(origin, &at))
    else {
        return false;
    };
    law.hosts.get(host).is_some_and(|v| v == "production")
}

/// Where an order of `origin` goes and in which account: the venue's declared order endpoint
/// now, the host (the deployment's pinned one, else the venue's declared default; a client
/// names neither), and the account, which for an HTTP venue is the credential's and for a
/// broker session is the session's managed account, else the one `named`, else the only one
/// the world state holds for the origin.
fn destination(
    view: &View,
    origin: &str,
    named: Option<&str>,
    local: &Local,
    at: &UtcInstant,
) -> Result<(Option<OrderEndpointConfig>, String, String), Refusal> {
    let endpoint = view.order_endpoint_config(origin, at).cloned();
    let host = match &local.host {
        Some(h) => h.to_string(),
        None => match &endpoint {
            Some(c) => c.default_host.clone(),
            None => String::new(),
        },
    };
    let account = match endpoint.as_ref().map(|c| c.transport) {
        Some(OrderTransport::TwsProto) => {
            if let Some((session_account, _)) = local.sessions.get(&host) {
                if named.is_some_and(|account| account != session_account) {
                    return Err(Refusal::reply("account_mismatch"));
                }
                session_account.clone()
            } else if let Some(account) = named {
                account.to_owned()
            } else {
                let accounts: std::collections::BTreeSet<_> = view
                    .accounts()
                    .keys()
                    .filter_map(|(o, a, _)| (o == origin && !a.is_empty()).then_some(a))
                    .collect();
                if accounts.len() != 1 {
                    return Err(Refusal::reply("ambiguous_or_missing_broker_account"));
                }
                accounts
                    .into_iter()
                    .next()
                    .expect("one managed account")
                    .clone()
            }
        }
        Some(OrderTransport::Http1Tls) | None => match named {
            Some(sub)
                if !sub.is_empty()
                    && sub != local.credential_account.as_ref()
                    && !local.credential_account.is_empty()
                    && view.has_recourse_link(origin, &local.credential_account, sub) =>
            {
                sub.to_owned()
            }
            _ => local.credential_account.to_string(),
        },
    };
    Ok((endpoint, host, account))
}

// classified(estimated_band): initial byte headroom for WAL OrderIntent metadata JSON fields
const WAL_OVERHEAD_BYTES: usize = 384;

/// Zero-`serde_json::Value` outbound order/cancel submission prepared directly from an
/// [`OrderRequest`] and live `View`. Holds the exact wire JSON bytes to be written to the venue
/// socket alongside the single independent decode verified against `#![no_std]` `exact::funding`.
#[derive(Clone)]
struct PreparedSubmission {
    prepared: Arc<PreparedWire>,
    grant: Option<Arc<GrantBytes>>,
    rights: Option<Arc<prepare::Rights>>,
    funding: Option<view::state::FundingRevision>,
    direct: Option<Arc<prepare::Direct>>,
    deadline_monotonic_ns: u64,
    authorized: Option<Arc<view::Exercise>>,
    /// Confirmed parent IOC filled quantity when this submission is a contingent sequential child.
    contingent_parent_filled: Option<Q>,
}

impl std::ops::Deref for PreparedSubmission {
    type Target = NativeWire;

    fn deref(&self) -> &Self::Target {
        &self.prepared.wire
    }
}

struct NativeWire {
    client_order_id: String,
    origin: String,
    account: Option<String>,
    method: String,
    target: String,
    asset: String,
    worst_debit: String,
    worst_loss: String,
    body_bytes: Vec<u8>,
    decoded: Option<(DecodedOrderWire, Q, Q)>,
    cancel_client_order_id: Option<String>,
    cancel_order_ids: Vec<String>,
    decision: Option<view::DecisionRef>,
}

struct PreparedWire {
    wire: NativeWire,
    wal: Vec<u8>,
    liquidity_at: usize,
    debit: Q,
    loss: Q,
}

impl NativeWire {
    fn prepare(self, deadline_monotonic_ns: u64, account: &str) -> Result<PreparedSubmission, Refusal> {
        let debit = read_decimal(self.worst_debit.as_bytes(), Exponents::None)
            .ok_or_else(|| Refusal::recorded(account, "invalid_worst_debit"))?;
        let loss = read_decimal(self.worst_loss.as_bytes(), Exponents::None)
            .ok_or_else(|| Refusal::recorded(account, "invalid_worst_loss"))?;
        let mut out = Vec::with_capacity(self.body_bytes.len() + self.target.len());
        out.extend_from_slice(b"{\"method\":");
        write_json_str(&mut out, &self.method);
        out.extend_from_slice(b",\"target\":");
        write_json_str(&mut out, &self.target);
        out.extend_from_slice(b",\"body\":");
        if self.body_bytes.is_empty() {
            out.extend_from_slice(b"null");
        } else {
            out.extend_from_slice(&self.body_bytes);
        }
        let liquidity_at = out.len();
        if self.decoded.is_none() {
            if let Some(client) = self.cancel_client_order_id.as_deref() {
                out.extend_from_slice(b",\"cancel_client_order_id\":");
                write_json_str(&mut out, client);
            }
            if !self.cancel_order_ids.is_empty() {
                out.extend_from_slice(b",\"cancel_order_ids\":[");
                for (idx, id) in self.cancel_order_ids.iter().enumerate() {
                    if idx > 0 {
                        out.push(b',');
                    }
                    write_json_str(&mut out, id);
                }
                out.push(b']');
            }
        }
        if let Some(decision) = &self.decision {
            out.extend_from_slice(b",\"decision\":");
            write_decision_json_bytes(&mut out, decision);
        }
        Ok(PreparedSubmission {
            grant: None,
            rights: None,
            funding: None,
            direct: None,
            prepared: Arc::new(PreparedWire { wire: self, wal: out, liquidity_at, debit, loss }),
            deadline_monotonic_ns,
            authorized: None,
            contingent_parent_filled: None,
        })
    }
}

enum HandledSubmission {
    Prepared(PreparedSubmission),
    #[cfg(test)]
    Wire(Value),
}

fn write_reading_json_bytes(
    out: &mut Vec<u8>,
    cut: u64,
    wall_ns: u64,
    monotonic_ns: u64,
    host: &str,
    broker_client: Option<u32>,
    cell_witness: Option<intake::liquidity::CellWitness>,
) {
    out.extend_from_slice(b"{\"cut\":");
    out.extend_from_slice(cut.to_string().as_bytes());
    out.extend_from_slice(b",\"wall_ns\":");
    out.extend_from_slice(wall_ns.to_string().as_bytes());
    out.extend_from_slice(b",\"monotonic_ns\":");
    out.extend_from_slice(monotonic_ns.to_string().as_bytes());
    out.extend_from_slice(b",\"host\":");
    write_json_str(out, host);
    out.extend_from_slice(b",\"broker_client\":");
    match broker_client {
        Some(c) => out.extend_from_slice(c.to_string().as_bytes()),
        None => out.extend_from_slice(b"null"),
    }
    if let Some(w) = cell_witness {
        out.extend_from_slice(b",\"cell_witness\":{\"slot\":");
        out.extend_from_slice(w.slot.to_string().as_bytes());
        out.extend_from_slice(b",\"book_seq\":");
        out.extend_from_slice(w.book_seq.to_string().as_bytes());
        out.extend_from_slice(b",\"receipt_seq\":");
        out.extend_from_slice(w.receipt_seq.to_string().as_bytes());
        out.extend_from_slice(b",\"epoch\":");
        out.extend_from_slice(w.epoch.to_string().as_bytes());
        out.extend_from_slice(b",\"flags\":");
        out.extend_from_slice(w.flags.to_string().as_bytes());
        out.push(b'}');
    }
    out.push(b'}');
}

fn write_byte_array_json(out: &mut Vec<u8>, bytes: &[u8]) {
    out.push(b'[');
    write_byte_list(out, bytes);
    out.push(b']');
}

fn write_byte_list(out: &mut Vec<u8>, bytes: &[u8]) {
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            out.push(b',');
        }
        // classified(wire_fact): RFC 8259 section 6 decimal JSON octet needs a hundreds digit at 100
        if *b >= 100 {
            out.push(b'0' + b / 100);
        }
        // classified(wire_fact): RFC 8259 section 6 decimal JSON octet needs a tens digit at 10
        if *b >= 10 {
            out.push(b'0' + (b / 10) % 10);
        }
        out.push(b'0' + b % 10);
    }
}

// Routed by the recorded capture digest. The first authorized intent
// of this writer requires an explicit occurrence and its complete witness.
const EXERCISE_SCHEMA: &str = "semarb.exercise.v1";

/// The WAL holds the complete canonical Exercise as a JSON byte array.
/// Keep the sections between changing words in final decimal form.
struct GrantBytes {
    fixed: Vec<Vec<u8>>,
    scratch: std::sync::Mutex<Vec<u8>>,
}

impl GrantBytes {
    fn prepare(exercise: &view::Exercise) -> Self {
        use view::encoding::Encoded;
        let mut fixed = Vec::with_capacity(2 + 2 * exercise.reads.len());
        let mut bytes = Vec::with_capacity(64);
        let mut store = |bytes: &mut Vec<u8>| {
            let mut part = Vec::with_capacity(bytes.len() * 4);
            write_byte_list(&mut part, bytes);
            fixed.push(part);
            bytes.clear();
        };
        exercise.request.encode_action(&mut bytes);
        store(&mut bytes);
        exercise.request.encode_authority(&mut bytes);
        exercise.reads.len().encode(&mut bytes);
        for read in &exercise.reads {
            read.encode_source(&mut bytes);
            store(&mut bytes);
            read.encode_binding(&mut bytes);
            store(&mut bytes);
            read.encode_age(&mut bytes);
        }
        store(&mut bytes);
        Self { fixed, scratch: std::sync::Mutex::new(bytes) }
    }

    fn write(&self, out: &mut Vec<u8>, exercise: &view::Exercise) -> Result<(), String> {
        if self.fixed.len() != 2 + 2 * exercise.reads.len() {
            return Err("grant_read_count_changed".into());
        }
        let mut bytes = self.scratch.try_lock().map_err(|_| "grant_in_use")?;
        out.push(b'[');
        out.extend_from_slice(&self.fixed[0]);
        let mut append = |bytes: &mut Vec<u8>, tail: &[u8]| {
            out.push(b',');
            write_byte_list(out, bytes);
            bytes.clear();
            out.push(b',');
            out.extend_from_slice(tail);
        };
        exercise.request.encode_deadline(&mut bytes);
        append(&mut bytes, &self.fixed[1]);
        for (read, pair) in exercise.reads.iter().zip(self.fixed[2..].as_chunks::<2>().0) {
            read.encode_sequence(&mut bytes);
            append(&mut bytes, &pair[0]);
            read.encode_publication(&mut bytes);
            append(&mut bytes, &pair[1]);
        }
        out.push(b']');
        Ok(())
    }
}

fn write_decision_json_bytes(out: &mut Vec<u8>, d: &view::DecisionRef) {
    out.extend_from_slice(b"{\"menu\":");
    write_byte_array_json(out, &d.menu);
    out.extend_from_slice(b",\"alternative\":");
    out.extend_from_slice(d.alternative.to_string().as_bytes());
    out.extend_from_slice(b",\"chain\":");
    write_byte_array_json(out, &d.chain);
    out.extend_from_slice(b",\"cut\":");
    out.extend_from_slice(d.cut.to_string().as_bytes());
    out.push(b'}');
}

#[allow(clippy::too_many_arguments)]
fn write_prepared_wal_bytes(
    prep: &PreparedSubmission,
    is_cancel: bool,
    liquidity: Option<&intake::liquidity::CheckedLiquidity>,
    admitted_cut: u64,
    wall_ns: u64,
    monotonic_ns: u64,
    host: &str,
    broker_client: Option<u32>,
    cell_witness: Option<intake::liquidity::CellWitness>,
) -> Result<Vec<u8>, String> {
    if is_cancel != prep.decoded.is_none() {
        return Err("prepared_endpoint_changed".into());
    }
    let mut out = Vec::with_capacity(prep.prepared.wal.len() + WAL_OVERHEAD_BYTES);
    out.extend_from_slice(&prep.prepared.wal[..prep.prepared.liquidity_at]);
    if let Some(admission) = liquidity {
        out.extend_from_slice(b",\"liquidity\":");
        if admission.reservation.uses.is_empty() && admission.reservation.solicitation.is_none() {
            out.extend_from_slice(b"{\"schema\":1,\"cut\":");
            out.extend_from_slice(admission.reservation.cut.to_string().as_bytes());
            out.extend_from_slice(b",\"uses\":[]}");
        } else {
            let reservation = admission.encoded()?;
            serde_json::to_writer(&mut out, &reservation).map_err(|err| err.to_string())?;
        }
    }
    out.extend_from_slice(&prep.prepared.wal[prep.prepared.liquidity_at..]);
    if let Some(request) = &prep.authorized {
        out.extend_from_slice(b",\"authorized_request\":");
        prep.grant.as_ref().ok_or("grant_not_prepared")?.write(&mut out, request)?;
    }
    if let Some(parent_filled) = &prep.contingent_parent_filled {
        out.extend_from_slice(b",\"contingent_parent_filled\":");
        write_json_str(&mut out, &view::format_q_ratio(parent_filled));
    }
    out.extend_from_slice(b",\"admitted\":");
    write_reading_json_bytes(
        &mut out,
        admitted_cut,
        wall_ns,
        monotonic_ns,
        host,
        broker_client,
        cell_witness,
    );
    out.push(b'}');
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn write_guard_cancel_wal_bytes(
    method: &str,
    target: &str,
    body_bytes: &[u8],
    original_client_id: &str,
    venue_order_id: &str,
    reading_cut: u64,
    wall_ns: u64,
    monotonic_ns: u64,
    host: &str,
    broker_client: Option<u32>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(body_bytes.len() + WAL_OVERHEAD_BYTES);
    out.extend_from_slice(b"{\"method\":");
    write_json_str(&mut out, method);
    out.extend_from_slice(b",\"target\":");
    write_json_str(&mut out, target);
    out.extend_from_slice(b",\"body\":");
    if body_bytes.is_empty() {
        out.extend_from_slice(b"null");
    } else {
        out.extend_from_slice(body_bytes);
    }
    out.extend_from_slice(b",\"cancel_client_order_id\":");
    write_json_str(&mut out, original_client_id);
    out.extend_from_slice(b",\"cancel_order_ids\":[");
    write_json_str(&mut out, venue_order_id);
    out.extend_from_slice(b"],\"guard_cancel\":true,\"admitted\":");
    write_reading_json_bytes(
        &mut out,
        reading_cut,
        wall_ns,
        monotonic_ns,
        host,
        broker_client,
        None,
    );
    out.push(b'}');
    out
}

/// Build an outbound wire submission directly as UTF-8 JSON bytes from `request` and `folded`
/// without constructing intermediate `serde_json::Value` trees. Independently decodes the exact
/// serialized wire bytes once and prices them through `#![no_std]` `exact::funding`.
fn prepare_request_bytes(
    folded: &view::Folded,
    request: &OrderRequest,
    local: &Local,
) -> Result<PreparedSubmission, Refusal> {
    let view = &folded.view;
    let at = utc_from_wall_ns(local.wall_ns);
    let origin = request.origin.as_str();
    let (_, _, account) = destination(view, origin, request.account.as_deref(), local, &at)?;
    if request.account.as_ref().is_some_and(|named| *named != account) {
        return Err(Refusal::reply("account_mismatch"));
    }
    let refused = |reason: String| Refusal::recorded(&account, reason);
    let explicit_account = (!account.is_empty() && account != local.credential_account.as_ref())
        .then(|| account.clone());
    let prepare = |method: String, target: String, asset_code: String,
                   balance_grid: exact::num::PosQ, body_bytes: Vec<u8>| {
        let wire = decode_order_wire_bytes(origin, &body_bytes, folded)
            .map_err(|reason| refused(reason.to_owned()))?;
        let (debit, loss) = recompute_wire_order_bounds_for_decoded(
            folded,
            origin,
            &account,
            &method,
            &target,
            &wire,
            &at,
        )
        .map_err(|reason| refused(reason.to_owned()))?;
        let worst_debit =
            format_wire_decimal(&debit, &balance_grid, 2).map_err(refused)?;
        let worst_loss =
            format_wire_decimal(&loss, &balance_grid, 2).map_err(refused)?;
        NativeWire {
            client_order_id: request.client_order_id.clone(),
            origin: origin.to_owned(),
            account: explicit_account.clone(),
            method,
            target,
            asset: asset_code,
            worst_debit,
            worst_loss,
            body_bytes,
            decoded: Some((wire, debit, loss)),
            cancel_client_order_id: None,
            cancel_order_ids: Vec::new(),
            decision: request.decision.clone(),
        }.prepare(request.deadline_monotonic_ns, &account)
    };
    match &request.act {
        Act::Enter {
            listing,
            intent,
            quantity,
            limit,
            immediate,
            post_only,
        } => {
            let Ok(code) = std::str::from_utf8(listing.id().code()) else {
                return Err(refused("listing_code_is_not_text".to_owned()));
            };
            if !view
                .resolved_listing_by_code(origin, code)
                .is_some_and(|declared| declared.agreement == *listing)
            {
                return Err(refused("listing_not_declared".to_owned()));
            }
            let order = OutboundOrderIntent {
                origin: origin.to_owned(),
                account: account.clone(),
                client_order_id: request.client_order_id.clone(),
                listing_code: code.to_owned(),
                intent: *intent,
                qty: quantity.clone(),
                limit_price: limit.clone(),
                worst_debit: Q::zero(),
                worst_loss: Q::zero(),
                time_in_force: if *immediate {
                    TimeInForce::ImmediateOrCancel
                } else {
                    TimeInForce::GoodTillCanceled
                },
                post_only: *post_only,
                deadline_monotonic_ns: request.deadline_monotonic_ns,
            };
            let mut body_bytes = Vec::new();
            let meta = write_order_body_bytes(view, &order, &at, &mut body_bytes).map_err(refused)?;
            prepare(meta.method, meta.target, meta.asset_code, meta.balance_grid, body_bytes)
        }
        Act::RfqQuote { rfq_id, rfq_cut, observed, listing, yes_bid, no_bid, rest_remainder } => {
            let rfq = view.open_rfqs().get(&(origin.to_owned(), rfq_id.clone()))
                .ok_or_else(|| refused("unknown_rfq_id".into()))?;
            if rfq.cut != *rfq_cut || rfq.stamp != *observed {
                return Err(refused("rfq_evidence_changed".into()));
            }
            if &rfq.listing != listing {
                return Err(refused("rfq_listing_mismatch".into()));
            }
            let code = std::str::from_utf8(listing.id().code()).map_err(|e| refused(e.to_string()))?;
            let declared = view.resolved_listing_by_code(origin, code)
                .filter(|declared| declared.agreement == *listing)
                .ok_or_else(|| refused("rfq_listing_mismatch".into()))?;
            let cfg = view.order_endpoint_config(origin, &at)
                .ok_or_else(|| refused("missing_quote_protocol".into()))?;
            let tags = [("order_entry".to_owned(), "api".to_owned())];
            let terms = view.resolve_venue_terms(origin, &account, code, None, &tags, &at)
                .map_err(|e| refused(e.to_owned()))?;
            let form = cfg.endpoints.iter().find_map(|rule| rule.quote.as_deref())
                .ok_or_else(|| refused("missing_quote_protocol".into()))?;
            let post_only = terms.conditions.quote_post_only(form)
                .map_err(|e| refused(e.to_owned()))?;
            terms.require_fees(false, post_only).map_err(|e| refused(e.to_owned()))?;
            let subaccount = form.subaccount.as_ref()
                .map(|_| codec::order_wire::quote_subaccount(&account))
                .transpose().map_err(|reason| refused(reason.to_owned()))?;
            let (method, target, body) = codec::order_wire::encode_rfq_quote(
                cfg, rfq_id, (yes_bid, no_bid), *rest_remainder, post_only, subaccount,
                rfq.details.allowed_leg_misses,
            ).map_err(refused)?;
            let asset = codec::order_wire::settlement_currency(&declared).map_err(refused)?;
            let bytes = serde_json::to_vec(&body).map_err(|e| refused(e.to_string()))?;
            prepare(method, target, asset, terms.balance_grid, bytes)
        }
        Act::Cancel {
            client_order_id: entered,
        } => {
            let direct_key = (origin.to_owned(), account.clone(), entered.clone());
            let (original_client_id, reserve) = match view.open_reserves().get(&direct_key) {
                Some(reserve) => (entered.as_str(), reserve),
                None => {
                    let Some(mapped) = view.client_order_id_for(origin, &account, entered) else {
                        return Err(refused("cancel_names_no_open_order".to_owned()));
                    };
                    let mapped_key = (origin.to_owned(), account.clone(), mapped.to_owned());
                    let Some(reserve) = view.open_reserves().get(&mapped_key) else {
                        return Err(refused("cancel_names_no_open_order".to_owned()));
                    };
                    (mapped, reserve)
                }
            };
            let Some(order_id) = view.exchange_order_id_for(origin, &account, original_client_id)
            else {
                return Err(refused("cancel_order_has_no_venue_id".to_owned()));
            };
            if origin.is_empty()
                || request.client_order_id.is_empty()
                || original_client_id.is_empty()
                || request.client_order_id == original_client_id
                || request.deadline_monotonic_ns == 0
            {
                return Err(refused("unscoped or reused cancellation ID".to_owned()));
            }
            let cfg = view
                .order_endpoint_config(origin, &at)
                .ok_or_else(|| refused("no active order protocol".to_owned()))?;
            let listing = reserve
                .listing
                .as_ref()
                .map(|agreement| std::str::from_utf8(agreement.id().code()))
                .transpose()
                .map_err(|err| refused(err.to_string()))?;
            let template = CancelTemplate::compile(cfg).map_err(refused)?;
            let mut target = String::new();
            let mut body_bytes = Vec::new();
            let method = template
                .render_into(&order_id, listing, &mut target, &mut body_bytes)
                .map_err(refused)?
                .to_owned();
            if view.check_order_endpoint(origin, &method, &target, &at)
                != EndpointDecision::AllowedCancel
            {
                return Err(refused("cancel endpoint is inactive".to_owned()));
            }
            let asset = std::str::from_utf8(reserve.asset.id().code())
                .map_err(|err| refused(err.to_string()))?
                .to_owned();
            NativeWire {
                client_order_id: request.client_order_id.clone(),
                origin: origin.to_owned(),
                account: explicit_account,
                method,
                target,
                asset,
                worst_debit: "0".to_owned(),
                worst_loss: "0".to_owned(),
                body_bytes,
                decoded: None,
                cancel_client_order_id: Some(original_client_id.to_owned()),
                cancel_order_ids: vec![order_id],
                decision: request.decision.clone(),
            }.prepare(request.deadline_monotonic_ns, &account)
        }
    }
}

fn check_shard<'a>(
    view: &View,
    origin: &str,
    account: &str,
    wire: &DecodedOrderWire,
    asset: &Asset,
    debit: &Q,
    active_overlay: impl Iterator<Item = &'a PendingIntent>,
) -> Result<(), Refusal> {
    let our_shard = view.listing_param_scalar(origin, &wire.listing_code, b"exchange_index");
    let pending_shard_debit = match our_shard.as_ref() {
        Some(shard) => active_overlay
            .filter(|pending| {
                !pending.released
                    && pending.origin == origin
                    && pending.account == account
                    && &pending.asset == asset
                    && pending.listing_code.as_deref()
                        .and_then(|code| view.listing_param_scalar(origin, code, b"exchange_index"))
                        .is_none_or(|other| &other == shard)
            })
            .fold(Q::zero(), |sum, pending| sum.add(&pending.worst_debit)),
        None => Q::zero(),
    };
    let total_shard_debit = debit.add(&pending_shard_debit);
    if !view.check_shard_funded(origin, account, &wire.listing_code, &total_shard_debit) {
        return Err(Refusal::recorded(account, "insufficient_shard_balance"));
    }
    Ok(())
}

/// A not-yet-folded order must constrain the very same funding coordinates
/// as an open order in the keeper. A different currency on the same account
/// or a recourse-linked account can invalidate the available figure.
fn check_pending_funding<'a>(
    view: &View,
    origin: &str,
    account: &str,
    asset: &Asset,
    debit: &Q,
    overlay: impl Iterator<Item = &'a PendingIntent>,
) -> Result<(), Refusal> {
    if view.check_account_fills(origin, account).is_err() {
        return Err(Refusal::recorded(account, "fill_contradicts_own_order"));
    }
    let pending = overlay.filter(|p| !p.released).map(|p| {
        (p.origin.as_str(), p.account.as_str(), &p.asset, &p.worst_debit)
    });
    match view.check_funded_with_pending(origin, account, asset, debit, pending) {
        // The funding component already requires conservation of every
        // included pool. Only a refusal needs to distinguish the root cause.
        Funded::Invalid { reason: exact::funding::FundingInvalid::ConservationRefused }
            if !matches!(view.check_pool_conservation(origin, account, asset), Verdict::Established { .. }) =>
        {
            Err(Refusal::recorded(account, "account_conservation_refused"))
        }
        Funded::Invalid { reason: exact::funding::FundingInvalid::ReserveMissing } => {
            Err(Refusal::recorded(account, "pending_shared_collateral"))
        }
        Funded::Admits { .. } => Ok(()),
        Funded::Short { .. } => Err(Refusal::recorded(account, "insufficient_buying_power")),
        Funded::Invalid { .. } => Err(Refusal::recorded(account, "balance_unproven")),
    }
}

fn check_order_account<'a>(
    view: &View,
    origin: &str,
    account: &str,
    wire: &DecodedOrderWire,
    at: &UtcInstant,
    overlay: impl Iterator<Item = &'a PendingIntent>,
) -> Result<(), Refusal> {
    let Some((_, law)) = view.capital_environment_term(origin, at) else {
        return Err(Refusal::recorded(account, "missing_venue_terms"));
    };
    if law.account_routes.is_empty() && !wire.reduce_only {
        return Ok(());
    }
    let listing = view.resolved_listing_by_code(origin, &wire.listing_code)
        .ok_or_else(|| Refusal::recorded(account, "missing_listing"))?;
    if wire.reduce_only {
        let Some((side, quantity)) = wire.position_commitment() else {
            return Err(Refusal::recorded(account, "missing_close_quantity"));
        };
        let pending = overlay.filter_map(|intent| {
            let (direction, qty) = intent.position.as_ref()?;
            (!intent.released && intent.origin == origin && intent.account == account
                && intent.listing_code.as_ref() == Some(&wire.listing_code) && side == *direction)
                .then(|| qty.clone())
        });
        match view.check_close_inventory(origin, account, &listing.agreement, side, &quantity, pending) {
            Funded::Admits { .. } => {}
            Funded::Short { .. } => return Err(Refusal::recorded(account, "close_quantity_exceeded")),
            Funded::Invalid { .. } => return Err(Refusal::recorded(account, "position_unproven")),
        }
    }
    if law.account_routes.is_empty() {
        return Ok(());
    }
    intake::clearing::clearing_account(view, origin, &listing, at, [account])
        .map_err(|_| Refusal::recorded(account, "listing_account_mismatch"))?;
    Ok(())
}

/// Direct-byte custody admission equivalent to [`admit_with_overlay_and_cell`] for live
/// [`PreparedSubmission`] requests, avoiding intermediate `serde_json::Value` trees and redundant
/// wire-body re-decoding while enforcing identical conservation, funding, shard, lifecycle,
/// displayed-liquidity, and destination invariants.
fn admit_prepared_with_overlay_and_cell(
    folded: &view::Folded,
    overlay: &[PendingIntent],
    prep: &PreparedSubmission,
    local: &Local,
    cell: Option<(u32, &tape::shm::cells::CellRead)>,
) -> Result<Admitted, Refusal> {
    check_admission(folded, overlay, prep, local, cell, None)
}

fn check_admission(
    folded: &view::Folded,
    overlay: &[PendingIntent],
    prep: &PreparedSubmission,
    local: &Local,
    cell: Option<(u32, &tape::shm::cells::CellRead)>,
    binding: Option<&mut Option<intake::liquidity::PreparedBook>>,
) -> Result<Admitted, Refusal> {
    let view = &folded.view;
    let active_overlay = || overlay.iter().filter(|intent| intent.seq >= view.cut_u64());
    if prep.client_order_id.is_empty() {
        return Err(Refusal::reply("missing_client_order_id"));
    }
    if prep.origin.is_empty() {
        return Err(Refusal::reply("missing_origin"));
    }
    let client_order_id = prep.client_order_id.as_str();
    let origin = prep.origin.as_str();
    let now_utc = utc_from_wall_ns(local.wall_ns);
    let named = prep.account.as_deref().filter(|s| !s.is_empty());
    let (ep_cfg_opt, resolved_host, account_owned) =
        destination(view, origin, named, local, &now_utc)?;
    let account = account_owned.as_str();
    let commitments = || active_overlay().chain(prep.rights.iter().flat_map(|rights| {
        rights.remaining(view, origin, account, client_order_id, overlay, local.monotonic_ns)
    }));
    let identity = (
        origin.to_owned(),
        account.to_owned(),
        client_order_id.to_owned(),
    );
    if view.has_client_order_id(origin, account, client_order_id)
        || view.submission_cut(&identity).is_some()
        || view.liquidity_dispatches().contains_key(&identity)
        || active_overlay().any(|pending| {
            pending.origin == origin
                && pending.account == account
                && pending.client_order_id == client_order_id
        })
    {
        return Err(Refusal::reply("duplicate_client_order_id"));
    }
    let method = prep.method.as_str();
    let target = prep.target.as_str();
    let ep_decision = view.check_order_endpoint(origin, method, target, &now_utc);
    if matches!(ep_decision, EndpointDecision::Denied) {
        return Err(Refusal::recorded(account, "endpoint_not_allowlisted"));
    }
    let Some(ep_cfg) = ep_cfg_opt else {
        return Err(Refusal::recorded(account, "missing_venue_terms"));
    };
    if !check_body_idempotency_bytes(
        &prep.body_bytes,
        &ep_cfg.idempotency_body_keys,
        client_order_id,
    ) {
        return Err(Refusal::recorded(account, "client_order_id_body_mismatch"));
    }
    let deadline_mono = prep.deadline_monotonic_ns;
    let Some(rem_ns) = deadline_mono.checked_sub(local.monotonic_ns) else {
        return Err(Refusal::recorded(account, "deadline_expired"));
    };
    if rem_ns == 0 {
        return Err(Refusal::recorded(account, "deadline_expired"));
    }
    let worst_debit = &prep.prepared.debit;
    let worst_loss = &prep.prepared.loss;
    let is_cancel = matches!(ep_decision, EndpointDecision::AllowedCancel);
    if is_cancel {
        if worst_debit.is_negative() || worst_loss.is_negative() {
            return Err(Refusal::recorded(account, "negative_cancel_debit_or_loss"));
        }
    } else if !worst_debit.is_positive() || !worst_loss.is_positive() {
        return Err(Refusal::recorded(account, "non_positive_debit_or_loss"));
    }

    let (body_debit, body_loss) = if is_cancel {
        (Q::zero(), Q::zero())
    } else {
        let Some((_, ref debit, ref loss)) = prep.decoded else {
            return Err(Refusal::recorded(account, "missing_order_body"));
        };
        (debit.clone(), loss.clone())
    };
    if matches!(worst_debit.compare(&body_debit), Cmp::Less)
        || matches!(worst_loss.compare(&body_loss), Cmp::Less)
    {
        return Err(Refusal::recorded(account, "declared_bound_below_wire_body"));
    }
    let effective_debit = worst_debit.max(&body_debit);
    let effective_loss = worst_loss.max(&body_loss);
    let asset = Asset::of(Scoped::of(b"asset", prep.asset.as_bytes()));

    if is_cancel && (!effective_debit.is_zero() || !effective_loss.is_zero()) {
        return Err(Refusal::recorded(
            account,
            "charged_cancel_requires_admitted_program",
        ));
    }
    if is_cancel {
        let word_ok = view
            .word()
            .is_some_and(|w| w.acting.iter().any(|o| o == origin));
        if !word_ok {
            return Err(Refusal::recorded(account, "origin_not_permitted_by_word"));
        }
        let mut targets: Vec<&str> = prep.cancel_order_ids.iter().map(String::as_str).collect();
        if targets.is_empty() && ep_cfg.transport == OrderTransport::TwsProto {
            if let Some(spec) = prep.cancel_client_order_id.as_deref() {
                targets.push(spec);
            }
        }
        if targets.is_empty() {
            return Err(Refusal::recorded(
                account,
                "cancel_post_encumbrance_unproven",
            ));
        }
        if let Err(reason) = verify_cancel_targets(
            view,
            origin,
            account,
            &asset,
            &targets,
            prep.cancel_client_order_id.as_deref(),
            None,
        ) {
            return Err(Refusal::recorded(account, reason));
        }
    } else {
        if !view
            .word()
            .is_some_and(|w| w.acting.iter().any(|o| o == origin))
        {
            return Err(Refusal::recorded(account, "origin_not_permitted_by_word"));
        }
        check_pending_funding(view, origin, account, &asset, &effective_debit, commitments())?;
    }

    let mut position = None;
    let mut listing_code = None;
    let (liquidity, cell_witness) = if is_cancel {
        (None, None)
    } else {
        let Some((ref wire, _, _)) = prep.decoded else {
            return Err(Refusal::recorded(account, "missing_order_body"));
        };
        check_order_account(view, origin, account, wire, &now_utc, commitments())?;
        position = wire.position_commitment();
        check_shard(view, origin, account, wire, &asset, &effective_debit, commitments())?;
        listing_code = Some(wire.listing_code.clone());
        let listing = view
            .resolved_listing_by_code(origin, &wire.listing_code)
            .ok_or_else(|| Refusal::recorded(account, "listing_not_declared"))?;
        listing_trades(view, origin, &listing.agreement)
            .map_err(|reason| Refusal::recorded(account, reason))?;

        let extra_liq: Vec<(view::ReserveKey, &view::liquidity::RecordedLiquidityReservation)> =
            active_overlay()
                .filter(|pending| !pending.released)
                .filter_map(|pending| {
                    let reservation = pending.liquidity.as_ref()?;
                    Some((
                        (
                            pending.origin.clone(),
                            pending.account.clone(),
                            pending.client_order_id.clone(),
                        ),
                        reservation,
                    ))
                })
                .collect();
        if let Some(book) = binding.filter(|_| !wire.post_only
            && !matches!(wire.qty, codec::order_wire::OrderQtyWire::RfqQuote { .. }))
        {
            *book = Some(intake::liquidity::PreparedBook::bind(folded, origin, wire, &now_utc)
                .map_err(|why| Refusal::recorded(account, why))?);
            (None, None)
        } else if let Some((slot, cell_read)) = cell {
            match intake::liquidity::admit_wire_liquidity_from_cell_decoded(
                folded, origin, wire, &now_utc, slot, cell_read, &extra_liq,
            ) {
                Ok((admission, witness)) => (Some(admission), witness),
                Err(reason) => return Err(Refusal::recorded(account, &reason)),
            }
        } else {
            match intake::liquidity::admit_wire_liquidity_with_overlay_decoded(
                folded, origin, wire, &now_utc, &extra_liq,
            ) {
                Ok(admission) => (Some(admission), None),
                Err(reason) => return Err(Refusal::recorded(account, &reason)),
            }
        }
    };

    if let Some(cited) = &prep.decision {
        if cited.cut > view.cut_u64() {
            return Err(Refusal::recorded(account, "decision_cites_a_later_cut"));
        }
    }
    if resolved_host.is_empty() {
        return Err(Refusal::recorded(account, "missing_order_host"));
    }
    if matches!(ep_cfg.transport, OrderTransport::Http1Tls) && !local.credentialed {
        return Err(Refusal::recorded(account, "no_credentials_for_origin"));
    }
    if matches!(ep_cfg.transport, OrderTransport::Http1Tls) {
        // classified(wire_fact): RFC 2818 default HTTPS port
        let (host, _) = split_host_port(&resolved_host, 443);
        if !production_destination(view, origin, host) {
            return Err(Refusal::reply("unverified_order_destination"));
        }
    }
    let broker_cancel = if matches!(ep_cfg.transport, OrderTransport::TwsProto) && is_cancel {
        local.sessions.get(&resolved_host).map(|(_, client)| {
            prep.cancel_client_order_id
                .as_deref()
                .or_else(|| extract_endpoint_id_param(&ep_cfg, method, target))
                .and_then(|id| view.cancellation_address(origin, account, &client.to_string(), id))
                .map(str::to_owned)
        })
    } else {
        None
    };
    Ok(Admitted {
        cut: view.cut_u64(),
        remaining_ns: rem_ns,
        method: prep.method.clone(),
        target: prep.target.clone(),
        worst_debit: prep.worst_debit.clone(),
        worst_loss: prep.worst_loss.clone(),
        asset: prep.asset.clone(),
        deadline_monotonic_ns: deadline_mono,
        account: account_owned,
        endpoint: ep_cfg,
        host: resolved_host,
        cancel: is_cancel,
        effective_debit,
        listing_code,
        position,
        liquidity,
        cell_witness,
        broker_cancel,
    })
}

/// The venue wire for an order request, in the form [`admit`] reads: the venue's declared
/// submit or cancel endpoint, the body its order terms write for this listing, and as the
/// declared worst debit and loss exactly what those terms price the body at. Nothing in it is
/// the requester's: a request names an order, and the venue's terms in the world state say
/// what that order is on the wire and what it can cost.
pub fn wire_request(folded: &view::Folded, request: &OrderRequest, local: &Local) -> Result<Value, Refusal> {
    let view = &folded.view;
    let at = utc_from_wall_ns(local.wall_ns);
    let origin = request.origin.as_str();
    let (_, _, account) = destination(view, origin, request.account.as_deref(), local, &at)?;
    if request.account.as_ref().is_some_and(|named| *named != account) {
        return Err(Refusal::reply("account_mismatch"));
    }
    let refused = |reason: String| Refusal::recorded(&account, reason);
    let mut wire = match &request.act {
        Act::Enter {
            listing,
            intent,
            quantity,
            limit,
            immediate,
            post_only,
        } => {
            let Ok(code) = std::str::from_utf8(listing.id().code()) else {
                return Err(refused("listing_code_is_not_text".to_owned()));
            };
            if !view
                .resolved_listing_by_code(origin, code)
                .is_some_and(|declared| declared.agreement == *listing)
            {
                return Err(refused("listing_not_declared".to_owned()));
            }
            let mut order = OutboundOrderIntent {
                origin: origin.to_owned(),
                account: account.clone(),
                client_order_id: request.client_order_id.clone(),
                listing_code: code.to_owned(),
                intent: *intent,
                qty: quantity.clone(),
                limit_price: limit.clone(),
                worst_debit: Q::zero(),
                worst_loss: Q::zero(),
                time_in_force: if *immediate {
                    TimeInForce::ImmediateOrCancel
                } else {
                    TimeInForce::GoodTillCanceled
                },
                post_only: *post_only,
                deadline_monotonic_ns: request.deadline_monotonic_ns,
            };
            // The body is written first, priced by the venue's fee, tick and payout terms, and
            // then written again stating that price as its bound.
            let written = |order: &OutboundOrderIntent| -> Result<Value, Refusal> {
                let bytes = encode_order_submission(view, order, &at).map_err(refused)?;
                serde_json::from_slice(&bytes).map_err(|err| refused(err.to_string()))
            };
            let unpriced = written(&order)?;
            let (debit, loss) = recompute_wire_order_bounds_at(
                Some(folded),
                origin,
                &account,
                unpriced["method"].as_str().ok_or_else(|| refused("missing_method".to_owned()))?,
                unpriced["target"].as_str().ok_or_else(|| refused("missing_target".to_owned()))?,
                unpriced.get("body"),
                &at,
            )
            .map_err(|reason| refused(reason.to_owned()))?;
            order.worst_debit = debit;
            order.worst_loss = loss;
            written(&order)?
        }
        Act::RfqQuote { .. } => {
            let prep = prepare_request_bytes(folded, request, local)?;
            let body: Value = serde_json::from_slice(&prep.body_bytes)
                .map_err(|e| refused(e.to_string()))?;
            json!({
                "origin": prep.origin, "client_order_id": prep.client_order_id,
                "asset": prep.asset, "method": prep.method, "target": prep.target,
                "worst_debit": prep.worst_debit, "worst_loss": prep.worst_loss,
                "deadline_monotonic_ns": prep.deadline_monotonic_ns, "body": body,
            })
        }
        Act::Cancel {
            client_order_id: entered,
        } => {
            let direct_key = (origin.to_owned(), account.clone(), entered.clone());
            let (original_client_id, reserve) = match view.open_reserves().get(&direct_key) {
                Some(reserve) => (entered.as_str(), reserve),
                None => {
                    let Some(mapped) = view.client_order_id_for(origin, &account, entered) else {
                        return Err(refused("cancel_names_no_open_order".to_owned()));
                    };
                    let mapped_key = (origin.to_owned(), account.clone(), mapped.to_owned());
                    let Some(reserve) = view.open_reserves().get(&mapped_key) else {
                        return Err(refused("cancel_names_no_open_order".to_owned()));
                    };
                    (mapped, reserve)
                }
            };
            let Some(order_id) = view.exchange_order_id_for(origin, &account, original_client_id)
            else {
                return Err(refused("cancel_order_has_no_venue_id".to_owned()));
            };
            encode_order_cancellation(
                view,
                &OutboundCancel {
                    origin,
                    asset: &reserve.asset,
                    client_order_id: &request.client_order_id,
                    original_client_id,
                    order_id: &order_id,
                    listing: reserve.listing.as_ref(),
                    deadline_monotonic_ns: request.deadline_monotonic_ns,
                },
                &at,
            )
            .map_err(refused)?
        }
    };
    if !account.is_empty() && account != local.credential_account.as_ref() {
        wire["account"] = json!(account);
    }
    if let Some(decision) = &request.decision {
        wire["decision"] = json!({
            "menu": decision.menu,
            "alternative": decision.alternative,
            "chain": decision.chain,
            "cut": decision.cut,
        });
    }
    Ok(wire)
}

/// What arrives on the submission socket: an [`OrderRequest`]. This crate's own drills also
/// send the venue wire a request becomes, to put bodies no request can produce in front of
/// [`admit`]; no other build reads one.
#[derive(Clone)]
enum Asked {
    Request(Arc<view::Exercise>),
    #[cfg(test)]
    Wire(Value),
}

/// Whether a submission asks to cancel an order.
fn cancels(pending: &PendingSubmission, grants: &crate::decisions::grants::Shared) -> bool {
    match view::encoding::GrantTrigger::route(&pending.payload) {
        Ok(Some((seq, slot))) => {
            let Ok(book) = grants.try_lock() else { return false };
            return matches!(book.slot(seq, slot), Ok(slot) if slot.cancel);
        }
        Err(_) => return false,
        Ok(None) => {}
    }
    matches!(
        Asked::read(&pending.payload),
        Ok(Asked::Request(exercise)) if matches!(exercise.request.act, Act::Cancel { .. })
    )
}

impl Asked {
    fn parts(&self) -> (&str, &str, &[view::QuoteGuard]) {
        match self {
            Asked::Request(exercise) => {
                let request = &exercise.request;
                (request.client_order_id.as_str(), request.origin.as_str(), request.guards.as_slice())
            }
            #[cfg(test)]
            Asked::Wire(wire) => (
                wire["client_order_id"].as_str().expect("validated order id"),
                wire["origin"].as_str().expect("validated origin"),
                &[][..],
            ),
        }
    }

    fn semantic_guard(&self) -> Option<&view::SemanticGuard> {
        match self {
            Asked::Request(exercise) => exercise.request.semantic.as_ref(),
            #[cfg(test)]
            Asked::Wire(_) => None,
        }
    }

    /// The submission, with the order id and origin it names.
    fn read(payload: &[u8]) -> Result<Self, &'static str> {
        if let Some(exercise) = exercise::decode(payload) {
            let request = &exercise.request;
            if request.client_order_id.is_empty() {
                return Err("missing_client_order_id");
            }
            if request.origin.is_empty() {
                return Err("missing_origin");
            }
            return Ok(Self::Request(Arc::new(exercise)));
        }
        #[cfg(test)]
        {
            let Ok(wire) = serde_json::from_slice::<Value>(payload) else {
                return Err("invalid_json");
            };
            let Some(id) = wire["client_order_id"].as_str() else {
                return Err("missing_client_order_id");
            };
            if id.is_empty() {
                return Err("empty_client_order_id");
            }
            if wire["origin"].as_str().is_none_or(str::is_empty) {
                return Err("missing_origin");
            }
            Ok(Self::Wire(wire))
        }
        #[cfg(not(test))]
        Err("malformed_order_request")
    }
}

/// Admit one order request against the world state.
///
/// This is the whole of what an order is held to before its intent is written: the endpoint is
/// one the venue's terms declare for orders, the origin acts under the word, the declared worst
/// debit covers what the wire body can cost under the venue's fee and tick terms, the pool's
/// venue-reported cash net of its open reserves funds it, the displayed depth it would consume
/// is not already reserved, the deadline has not passed, and the destination is a host the
/// venue declares as production. It reads `view` and `local` and nothing else, so the same
/// request at the same cut is admitted or refused the same way wherever it is run.
pub fn admit(folded: &view::Folded, req: &Value, local: &Local) -> Result<Admitted, Refusal> {
    admit_with_overlay(folded, &[], req, local)
}

/// Like [`admit`], additionally overlaying `overlay` — this process's own `OrderIntent`s
/// sequenced at or after `folded.view.cut_u64()` that have not yet reached the fold.
pub fn admit_with_overlay(
    folded: &view::Folded,
    overlay: &[PendingIntent],
    req: &Value,
    local: &Local,
) -> Result<Admitted, Refusal> {
    admit_with_overlay_and_cell(folded, overlay, req, local, None)
}

/// Like [`admit_with_overlay`], optionally verifying taking-order displayed liquidity directly
/// against a Plane 2 shared-memory book cell `(slot, CellRead)` when `folded` is a Plane 1 Custody
/// fold (`folded.market.is_apart()`). Passive `post_only` orders and cancels require no cell.
pub fn admit_with_overlay_and_cell(
    folded: &view::Folded,
    overlay: &[PendingIntent],
    req: &Value,
    local: &Local,
    cell: Option<(u32, &tape::shm::cells::CellRead)>,
) -> Result<Admitted, Refusal> {
    let view = &folded.view;
    let active_overlay = || overlay.iter().filter(|intent| intent.seq >= view.cut_u64());
    let Some(client_order_id) = req["client_order_id"].as_str().filter(|s| !s.is_empty()) else {
        return Err(Refusal::reply("missing_client_order_id"));
    };
    let Some(origin) = req["origin"].as_str().filter(|s| !s.is_empty()) else {
        return Err(Refusal::reply("missing_origin"));
    };
    let now_utc = utc_from_wall_ns(local.wall_ns);
    let named = req
        .get("account")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| {
            req.get("body")
                .and_then(|b| b.get("account"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
        });
    let (ep_cfg_opt, resolved_host, account_owned) =
        destination(view, origin, named, local, &now_utc)?;
    let account = account_owned.as_str();
    // A malformed duplicate must not append PreSendRefused against another
    // request still awaiting its own first reply (including across restart).
    let identity = (
        origin.to_owned(),
        account.to_owned(),
        client_order_id.to_owned(),
    );
    if view
        .has_client_order_id(origin, account, client_order_id)
        || view.submission_cut(&identity).is_some()
        || view.liquidity_dispatches().contains_key(&identity)
        || active_overlay().any(|pending| {
            pending.origin == origin
                && pending.account == account
                && pending.client_order_id == client_order_id
        })
    {
        return Err(Refusal::reply("duplicate_client_order_id"));
    }
    let Some(method) = req["method"].as_str() else {
        return Err(Refusal::recorded(account, "missing_method"));
    };
    let Some(target) = req["target"].as_str() else {
        return Err(Refusal::recorded(account, "missing_target"));
    };
    let ep_decision = view
        .check_order_endpoint(origin, method, target, &now_utc);
    if matches!(ep_decision, EndpointDecision::Denied) {
        return Err(Refusal::recorded(account, "endpoint_not_allowlisted"));
    }
    let Some(ep_cfg) = ep_cfg_opt else {
        return Err(Refusal::recorded(account, "missing_venue_terms"));
    };
    let Some(debit_str) = req["worst_debit"].as_str() else {
        return Err(Refusal::recorded(account, "missing_worst_debit"));
    };
    let Some(loss_str) = req["worst_loss"].as_str() else {
        return Err(Refusal::recorded(account, "missing_worst_loss"));
    };
    let Some(deadline_mono) = req["deadline_monotonic_ns"].as_u64() else {
        return Err(Refusal::recorded(account, "missing_deadline"));
    };
    let Some(asset_code) = req["asset"].as_str() else {
        return Err(Refusal::recorded(account, "missing_asset"));
    };

    // Verify declared body idempotency key(s) match outer `client_order_id` when present.
    if let Some(body) = req.get("body").and_then(Value::as_object) {
        for key in &ep_cfg.idempotency_body_keys {
            if let Some(body_cid) = body.get(key.as_str()).and_then(Value::as_str) {
                if body_cid != client_order_id {
                    return Err(Refusal::recorded(account, "client_order_id_body_mismatch"));
                }
            }
        }
    }

    let Some(rem_ns) = deadline_mono.checked_sub(local.monotonic_ns) else {
        return Err(Refusal::recorded(account, "deadline_expired"));
    };
    if rem_ns == 0 {
        return Err(Refusal::recorded(account, "deadline_expired"));
    }

    let Some(worst_debit) = read_decimal(debit_str.as_bytes(), Exponents::None) else {
        return Err(Refusal::recorded(account, "invalid_worst_debit"));
    };
    let Some(worst_loss) = read_decimal(loss_str.as_bytes(), Exponents::None) else {
        return Err(Refusal::recorded(account, "invalid_worst_loss"));
    };
    let is_cancel = matches!(ep_decision, EndpointDecision::AllowedCancel);
    if is_cancel {
        if worst_debit.is_negative() || worst_loss.is_negative() {
            return Err(Refusal::recorded(account, "negative_cancel_debit_or_loss"));
        }
    } else if !worst_debit.is_positive() || !worst_loss.is_positive() {
        return Err(Refusal::recorded(account, "non_positive_debit_or_loss"));
    }

    // Independently recompute exact worst-case debit & loss from the wire order payload directly
    // through `#![no_std]` `exact::funding` / `exact::fees` — refuse any caller whose declared
    // bound understates the actual wire payload!
    let (body_debit, body_loss) = match recompute_wire_order_bounds_at(
        Some(folded),
        origin,
        account,
        method,
        target,
        req.get("body"),
        &now_utc,
    ) {
        Ok(pair) => pair,
        Err(reason) => {
            return Err(Refusal::recorded(account, reason));
        }
    };
    if matches!(worst_debit.compare(&body_debit), Cmp::Less)
        || matches!(worst_loss.compare(&body_loss), Cmp::Less)
    {
        return Err(Refusal::recorded(account, "declared_bound_below_wire_body"));
    }
    let effective_debit = worst_debit.max(&body_debit);
    let effective_loss = worst_loss.max(&body_loss);

    let asset = Asset::of(Scoped::of(b"asset", asset_code.as_bytes()));

    if is_cancel && (!effective_debit.is_zero() || !effective_loss.is_zero()) {
        return Err(Refusal::recorded(account, "charged_cancel_requires_admitted_program"));
    }
    if is_cancel {
        // Risk-reducing cancel: admit whenever the origin acts under the word AND `#![no_std]`
        // `exact::certificate::check_cancel_relief` establishes non-increasing encumbrance (from
        // derived active-order relief and/or explicit `post_cancel_encumbrance`), even when the
        // pool has no free cash.
        let word_ok = view
            .word()
            .is_some_and(|w| w.acting.iter().any(|o| o == origin));
        if !word_ok {
            return Err(Refusal::recorded(account, "origin_not_permitted_by_word"));
        }
        let declared_post_enc = match req.get("post_cancel_encumbrance") {
            None | Some(Value::Null) => None,
            Some(v) => match read_json_q(v) {
                Some(q) if !q.is_negative() => Some(q),
                _ => {
                    return Err(Refusal::recorded(account, "invalid_post_cancel_encumbrance"));
                }
            },
        };
        if let Err(reason) = verify_cancel(
            view,
            &ep_cfg,
            origin,
            account,
            &asset,
            method,
            target,
            req,
            declared_post_enc.as_ref(),
        ) {
            return Err(Refusal::recorded(account, reason));
        }
    } else {
        if !view
            .word()
            .is_some_and(|w| w.acting.iter().any(|o| o == origin))
        {
            return Err(Refusal::recorded(account, "origin_not_permitted_by_word"));
        }
        check_pending_funding(view, origin, account, &asset, &effective_debit, active_overlay())?;
    }

    let mut position = None;
    let mut listing_code = None;
    if let Some(raw_body) = req.get("body") {
        if !is_cancel {
            if let Ok(wire) = decode_order_wire(origin, raw_body, folded) {
                check_order_account(view, origin, account, &wire, &now_utc, active_overlay())?;
                position = wire.position_commitment();
                check_shard(view, origin, account, &wire, &asset, &effective_debit, active_overlay())?;
                listing_code = Some(wire.listing_code);
            }
        }
    }

    // The venue's own last word on the listing's life decides whether a new order may enter
    // it (`listing_trades`), before its book is read: a halt is the reason, not the book it
    // leaves. A cancel always goes.
    if !is_cancel {
        if let Some(body) = req.get("body") {
            let wire = decode_order_wire(origin, body, folded)
                .map_err(|reason| Refusal::recorded(account, reason))?;
            let listing = view
                .resolved_listing_by_code(origin, &wire.listing_code)
                .ok_or_else(|| Refusal::recorded(account, "listing_not_declared"))?;
            listing_trades(view, origin, &listing.agreement)
                .map_err(|reason| Refusal::recorded(account, reason))?;
        }
    }

    // Independently derive capacity use from the decoded wire payload and the current source
    // inventory. The caller cannot omit existing reservations or substitute a larger book.
    let (liquidity, cell_witness) = if is_cancel {
        (None, None)
    } else {
        let Some(body) = req.get("body") else {
            return Err(Refusal::recorded(account, "missing_order_body"));
        };
        let extra_liq: Vec<(view::ReserveKey, &view::liquidity::RecordedLiquidityReservation)> =
            active_overlay()
                .filter(|pending| !pending.released)
                .filter_map(|pending| {
                    let reservation = pending.liquidity.as_ref()?;
                    Some((
                        (
                            pending.origin.clone(),
                            pending.account.clone(),
                            pending.client_order_id.clone(),
                        ),
                        reservation,
                    ))
                })
                .collect();
        if let Some((slot, cell_read)) = cell {
            match intake::liquidity::admit_wire_liquidity_from_cell(
                folded,
                origin,
                body,
                &now_utc,
                slot,
                cell_read,
                &extra_liq,
            ) {
                Ok((admission, witness)) => (Some(admission), witness),
                Err(reason) => {
                    return Err(Refusal::recorded(account, &reason));
                }
            }
        } else {
            match intake::liquidity::admit_wire_liquidity_with_overlay(
                folded,
                origin,
                body,
                &now_utc,
                &extra_liq,
            ) {
                Ok(admission) => (Some(admission), None),
                Err(reason) => {
                    return Err(Refusal::recorded(account, &reason));
                }
            }
        }
    };

    // A decision is made on a state the tape already holds: the cut it cites is at or before
    // the cut this order is read at. Whether the digest it cites is the chain's at that cut is
    // for the audit, which replays to it.
    if let Some(cited) = req.get("decision") {
        if !cited["cut"].as_u64().is_some_and(|cut| cut <= view.cut_u64()) {
            return Err(Refusal::recorded(account, "decision_cites_a_later_cut"));
        }
    }
    if resolved_host.is_empty() {
        return Err(Refusal::recorded(account, "missing_order_host"));
    }
    if matches!(ep_cfg.transport, OrderTransport::Http1Tls) && !local.credentialed {
        return Err(Refusal::recorded(account, "no_credentials_for_origin"));
    }
    // An HTTP order goes only to a host the venue's own term declares as production.
    if matches!(ep_cfg.transport, OrderTransport::Http1Tls) {
        // classified(wire_fact): RFC 2818 default HTTPS port
        let (host, _) = split_host_port(&resolved_host, 443);
        if !production_destination(view, origin, host) {
            return Err(Refusal::reply("unverified_order_destination"));
        }
    }
    // A broker cancel addresses the order by the id the broker session gave it.
    let broker_cancel = if matches!(ep_cfg.transport, OrderTransport::TwsProto) && is_cancel {
        local.sessions.get(&resolved_host).map(|(_, client)| {
            req.get("cancel_client_order_id")
                .and_then(Value::as_str)
                .or_else(|| extract_endpoint_id_param(&ep_cfg, method, target))
                .and_then(|id| {
                    view.cancellation_address(origin, account, &client.to_string(), id)
                })
                .map(str::to_owned)
        })
    } else {
        None
    };
    Ok(Admitted {
        cut: view.cut_u64(),
        remaining_ns: rem_ns,
        method: method.to_owned(),
        target: target.to_owned(),
        worst_debit: debit_str.to_owned(),
        worst_loss: loss_str.to_owned(),
        asset: asset_code.to_owned(),
        deadline_monotonic_ns: deadline_mono,
        account: account_owned,
        endpoint: ep_cfg,
        host: resolved_host,
        cancel: is_cancel,
        effective_debit,
        listing_code,
        position,
        liquidity,
        cell_witness,
        broker_cancel,
    })
}

struct DirectReservation {
    wire: Arc<PreparedWire>,
    account: String,
    host: String,
}

#[allow(clippy::too_many_arguments)]
fn handle_order(
    pending: PendingSubmission,
    ledger: &Ledger,
    writer: &Arc<TapeWriter>,
    creds: &Credentials,
    host_overrides: &BTreeMap<String, String>,
    tws_cfg: Option<&TwsConfig>,
    broker_wake: &wire::poll::WakeHandle,
    http_pool: &mut OrderHttpPool,
    governor: &RateGovernor,
    stop: &StopSignal,
    run_id: u64,
    lane: &mut http::Lane,
    inbox: &mut OrderInbox,
    prior: Option<DirectReservation>,
    mut contingent_filled: Option<Q>,
    refresh: &mut Option<(PendingSubmission, DirectReservation, Option<Q>)>,
    mut staged_wal: Option<&mut Vec<StagedWal>>,
    wal_worker: &WalWorker,
) {
    let read = || {
        let Some(trigger) = view::encoding::GrantTrigger::decode(&pending.payload)? else {
            let message = Asked::read(&pending.payload)?;
            match &message {
                Asked::Request(exercise) if exercise.request.decision.is_some() => {
                    // The exclusive WAL prefix bounds every possible admission cut.
                    // The fold still checks its own (possibly earlier) prefix.
                    if exercise.request.decision.as_ref().is_some_and(|d| d.cut > writer.next_seq().0) {
                        return Err("decision_cites_a_later_cut");
                    }
                    let now = clock::now().monotonic_ns;
                    exercise::check(exercise, now)?;
                    let active = inbox.grants.try_lock().map_err(|_| "decision_publication_in_progress")?;
                    let (slot, slot_fresh) = if exercise.request.contingent.is_some() {
                        active.preflight_contingent(exercise, now)?
                    } else {
                        (active.preflight(exercise, now)?, true)
                    };
                    let rights = active.rights_for_order(&exercise.request.client_order_id);
                    drop(active);
                    slot.bind_full(exercise)?;
                    return Ok((message, Some(slot), rights, slot_fresh));
                }
                Asked::Request(exercise) => {
                    if !matches!(exercise.request.act, Act::Cancel { .. }) {
                        let active = inbox.grants.try_lock().map_err(|_| "decision_publication_in_progress")?;
                        return Ok((message, None, active.rights.clone(), true));
                    }
                }
                #[cfg(test)]
                Asked::Wire(_) => {}
            }
            return Ok((message, None, None, true));
        };
        let (slot, rights) = {
            let active = inbox.grants.try_lock().map_err(|_| "decision_publication_in_progress")?;
            (
                active.slot(trigger.seq, trigger.slot)?.clone(),
                active.scope_ref(trigger.seq).and_then(|s| s.rights.clone()),
            )
        };
        let exercise = slot.exercise(&trigger)?;
        let slot_fresh = match slot.check() {
            Ok(()) => true,
            Err(
                "funding_changed_before_commit"
                | "liquidity_binding_changed"
                | "custody_evidence_changed"
                | "reservation_advancing",
            ) => {
                slot.check_dispatch()?;
                false
            }
            Err(reason) => return Err(reason),
        };
        Ok((Asked::Request(exercise), Some(slot), rights, slot_fresh))
    };
    let (source, prepared, rights, slot_fresh) = match read() {
        Ok(value) => value,
        Err(reason) => {
            let _ = pending.reply(false, reason);
            return;
        }
    };
    // Contingent sequential child handling: park until parent IOC reaches a confirmed
    // terminal outcome on custody, then scale strictly downward to the parent's filled qty.
    let mut contingent_scaled_qty: Option<Q> = None;
    match &source {
        Asked::Request(exercise) => {
            if let Some(parent) = &exercise.request.contingent {
            let Act::Enter {
                quantity: authorized_qty,
                immediate: true,
                post_only: false,
                ..
            } = &exercise.request.act
            else {
                let _ = pending.reply(false, "invalid_contingent_request");
                return;
            };
            if !parent.parent_quantity.is_positive() {
                let _ = pending.reply(false, "invalid_contingent_request");
                return;
            }
            if clock::now().monotonic_ns >= exercise.request.deadline_monotonic_ns {
                let _ = pending.reply(false, "deadline_expired");
                return;
            }
            if contingent_filled.is_none() {
                let key = (parent.origin.clone(), parent.client_order_id.clone());
                let resolved = match inbox.completed_parents.get(&key).cloned() {
                    Some(outcome) => Some(outcome),
                    None => {
                        let p_origin = parent.origin.clone();
                        let p_account = parent.account.clone();
                        let p_cid = parent.client_order_id.clone();
                        match ledger.as_custody(move |folded| {
                            let cut = folded.view.cut_u64();
                            let outcome = folded.view.confirmed_parent_outcome(
                                &p_origin,
                                p_account.as_deref(),
                                &p_cid,
                            );
                            (cut, outcome)
                        }) {
                            Ok((cut, outcome)) => {
                                inbox.last_custody_cut = inbox.last_custody_cut.max(cut);
                                outcome
                            }
                            Err(Ended) => {
                                stop.trigger("order_boundary_ledger_ended");
                                let _ = pending.reply(false, "ledger_ended");
                                return;
                            }
                        }
                    }
                };
                match resolved {
                    None => {
                        ledger.contingent().watch(
                            parent.origin.clone(),
                            parent.account.clone(),
                            parent.client_order_id.clone(),
                        );
                        inbox
                            .contingent_children
                            .entry(key)
                            .or_default()
                            .push(ParkedContingent {
                                pending,
                                deadline_monotonic_ns: exercise.request.deadline_monotonic_ns,
                            });
                        return;
                    }
                    Some(view::ParentFillOutcome::Rejected) => {
                        let _ = pending.reply(false, "contingent_parent_rejected");
                        return;
                    }
                    Some(view::ParentFillOutcome::Uncertain) => {
                        let _ = pending.reply(false, "contingent_parent_uncertain");
                        return;
                    }
                    Some(view::ParentFillOutcome::Terminal { filled }) if !filled.is_positive() => {
                        let _ = pending.reply(false, "contingent_parent_unfilled");
                        return;
                    }
                    Some(view::ParentFillOutcome::Terminal { filled }) => {
                        contingent_filled = Some(filled);
                    }
                }
            }
            if let Some(filled) = &contingent_filled {
                let Some(scaled) = view::scale_contingent_quantity(
                    authorized_qty,
                    &parent.parent_quantity,
                    filled,
                    &parent.child_lot,
                ) else {
                    let _ = pending.reply(false, "contingent_scaled_quantity_zero");
                    return;
                };
                if scaled != *authorized_qty {
                    contingent_scaled_qty = Some(scaled);
                }
                // Re-check live book guards on direct contingent children before WAL commit.
                if prepared.is_none() && !exercise.request.guards.is_empty() {
                    for guard in &exercise.request.guards {
                        if let view::GuardSource::Book {
                            origin: g_origin,
                            listing: g_listing,
                        } = &guard.source
                        {
                            let Some((_, image, _)) =
                                inbox.read_shm_cell(g_origin, g_listing, run_id)
                            else {
                                let _ = pending.reply(false, "contingent_guard_book_missing");
                                return;
                            };
                            if let Err(reason) = exercise::check_book(Some(guard), &image) {
                                let _ = pending.reply(false, reason);
                                return;
                            }
                        }
                    }
                }
            }
            }
        }
        #[cfg(test)]
        Asked::Wire(_) => {}
    }
    let (client_order_id, origin, _) = source.parts();
    let renewed = prior.is_some();
    let asked = source.clone();
    // Prepared orders consume their local authorization. Only direct
    // submissions need a new custody read.
    let asked_at = (clock::now(), Instant::now());
    let mut local = match &prepared {
        Some(slot) => slot.local.clone(),
        None => Local::deployment(origin, host_overrides, creds),
    };
    local.wall_ns = asked_at.0.wall_ns;
    local.monotonic_ns = asked_at.0.monotonic_ns;
    local.sessions = Arc::clone(&inbox.broker.sessions);
    if let Some(sem) = asked.semantic_guard() {
        if let Err(reason) = ledger.guards().check_semantic_pre_send(sem, local.wall_ns) {
            let _ = pending.reply(false, reason);
            return;
        }
    }
    // Only evidence already adopted by custody can enter admission.
    let enter_info = match &asked {
        Asked::Request(_) if prepared.is_some() => None,
        Asked::Request(exercise) => match &exercise.request.act {
            Act::Enter {
                listing, post_only, ..
            } => Some((listing.clone(), *post_only)),
            Act::RfqQuote { listing, .. } => Some((listing.clone(), true)),
            Act::Cancel { .. } => None,
        },
        // A wire order names its listing as the typed one does once read against the state: a
        // taking order's depth is then read from its book's cell, as production's is.
        #[cfg(test)]
        Asked::Wire(wire) => {
            let (named_by, body) = (origin.to_owned(), wire.get("body").cloned());
            match ledger.as_folded(move |folded| {
                let decoded = codec::order_wire::decode_order_wire(&named_by, body.as_ref()?, folded);
                let Ok(decoded) = decoded else { return None };
                let listing = folded.view.resolved_listing_by_code(&named_by, &decoded.listing_code)?;
                Some((listing.agreement.clone(), decoded.post_only))
            }) {
                Ok(named) => named,
                Err(Ended) => {
                    stop.trigger("order_boundary_ledger_ended");
                    let _ = pending.reply(false, "ledger_ended");
                    return;
                }
            }
        }
    };
    let pin_required = enter_info.as_ref().map(|(listing, passive)| {
        (origin.to_owned(), view::scoped_key(listing.id()), !passive)
    });

    // Plane 2 SHM book cell read (lock-free seqlock copy, ~100 ns) performed strictly on the
    // boundary thread before reading `as_custody`. Passive `post_only` orders and cancels skip it.
    let mut direct_target = None;
    let shm_cell = match (&enter_info, &prepared, &asked) {
        (_, Some(slot), Asked::Request(order)) if matches!(order.request.act, Act::Enter { post_only: false, .. }) => {
            match slot.market.target(order) {
                Ok(cell) => cell,
                Err(reason) => {
                    let _ = pending.reply(false, reason);
                    return;
                }
            }
        }
        (Some((listing, false)), _, _) => inbox.read_shm_cell(origin, listing, run_id).map(|(slot, image, book)| {
            direct_target = Some((book, image.seq));
            (slot, image)
        }),
        _ => None,
    };

    let target_sequence = shm_cell.as_ref().map(|(_, image)| image.seq);
    let shm_target_cell = shm_cell.as_ref().map(|(_, cell)| cell.clone());

    // A local exercise never sends a question to the custody fold.
    // The exclusive boundary still sees all intents since the proof cut.
    // A partial-fill scaled contingent child (or one whose same-account parent's
    // fill/outcome refreshed custody funding) verifies funding and depth freshly
    // on custody while preserving the original grant reference.
    let use_custody_grant = contingent_scaled_qty.is_some() || !slot_fresh;
    let admission = if let (Some(slot), Asked::Request(exercise), false) =
        (prepared.as_ref(), &asked, use_custody_grant)
    {
        let Some(rights) = rights else {
            let _ = pending.reply(false, "missing_funded_rights");
            return;
        };
        let mut result = slot.activate(exercise, rights, &inbox.pending_intents, inbox.last_custody_cut,
            &local, shm_cell.as_ref().map(|(id, cell)| (*id, cell)));
        if let Ok((HandledSubmission::Prepared(prep), _)) = &mut result {
            prep.contingent_parent_filled = contingent_filled.clone();
        }
        let cut = match &result {
            Ok((_, admission)) => admission.cut,
            Err(err) => {
                let _ = pending.reply(false, &err.reason);
                return;
            }
        };
        Ok((cut, Vec::new(), (std::mem::take(&mut inbox.pending_intents),
            std::mem::take(&mut inbox.reserve_cursor), std::mem::take(&mut inbox.live_cancels)), Ok(result)))
    } else {
        // The boundary is the only writer and waits for this custody read.
        // Move its exact overlay to the fold and back without copying entries.
        let overlay = std::mem::take(&mut inbox.pending_intents);
        let mut cursor = std::mem::take(&mut inbox.reserve_cursor);
        let live = std::mem::take(&mut inbox.live_cancels);
        let grant_slot = prepared.clone();
        let scaled_qty = contingent_scaled_qty.clone();
        let parent_filled_arg = contingent_filled.clone();
        let read = move |folded: &view::Folded| {
            let cut = folded.view.cut_u64();
            let closed = cursor.closed(
                &folded.view,
                live.iter().map(|(key, order)| (key, order.enter_intent_seq)),
            );
            let state = (overlay, cursor, live);
            if !folded.view.is_custody_only() || !folded.market.is_apart() {
                return (cut, closed, state, Err("split_custody_required"));
            }
            if let Some((origin, key, takes_depth)) = pin_required.as_ref() {
                if folded.view.held_pin(key).is_none_or(|pin| pin.origin != *origin) {
                    return (cut, closed, state, Err("custody_listing_unbound"));
                }
                if *takes_depth && shm_cell.is_none() {
                    return (cut, closed, state, Err("missing_market_cells"));
                }
            }
            let cell_ref = shm_cell.as_ref().map(|(slot, cell)| (*slot, cell));
            let overlay = &state.0;
            let result = (|| match asked {
                Asked::Request(exercise) => {
                    let effective_request = match scaled_qty {
                        Some(qty) => {
                            let mut scaled = exercise.request.clone();
                            if let Act::Enter { quantity, .. } = &mut scaled.act {
                                *quantity = qty;
                            }
                            scaled
                        }
                        None => exercise.request.clone(),
                    };
                    if let Some(sem) = &effective_request.semantic {
                        folded
                            .view
                            .check_semantic_guard(sem, local.wall_ns)
                            .map_err(Refusal::reply)?;
                    }
                    let mut prep = prepare_request_bytes(folded, &effective_request, &local)?;
                    prep.rights = rights;
                    prep.contingent_parent_filled = parent_filled_arg;
                    if let Some(slot) = &grant_slot {
                        let wal = &mut Arc::get_mut(&mut prep.prepared)
                            .ok_or_else(|| Refusal::reply("shared_unpublished_wire"))?
                            .wal;
                        wal.extend_from_slice(br#","exercise_schema":"#);
                        write_json_str(wal, EXERCISE_SCHEMA);
                        wal.extend_from_slice(br#","exercise_id":"#);
                        serde_json::to_writer(wal, &slot.identity)
                            .map_err(|e| Refusal::reply(e.to_string()))?;
                        prep.authorized = Some(Arc::clone(&exercise));
                        prep.grant = slot.wire.grant.clone();
                    }
                    let admitted = admit_prepared_with_overlay_and_cell(
                        folded,
                        overlay,
                        &prep,
                        &local,
                        cell_ref,
                    )?;
                    if prior.is_some_and(|old| {
                        old.account != admitted.account || old.host != admitted.host
                            || old.wire.wal != prep.prepared.wal || old.wire.wire.asset != prep.asset
                            || old.wire.debit != prep.prepared.debit || old.wire.loss != prep.prepared.loss
                    }) {
                        return Err(Refusal::reply("reservation_changed"));
                    }
                    if !admitted.cancel && grant_slot.is_none() {
                        let proof = prepare::Direct::bind(&folded.view, &effective_request,
                            &admitted.account, local.wall_ns, direct_target).map_err(Refusal::reply)?;
                        prep.direct = Some(Arc::new(proof));
                    }
                    prep.funding = folded.view.funding_revision(&prep.origin, &admitted.account);
                    Ok((HandledSubmission::Prepared(prep), admitted))
                }
                #[cfg(test)]
                Asked::Wire(wire) => {
                    let admitted = admit_with_overlay_and_cell(
                        folded,
                        overlay,
                        &wire,
                        &local,
                        cell_ref,
                    )?;
                    Ok((HandledSubmission::Wire(wire), admitted))
                }
            })();
            (cut, closed, state, Ok(result))
        };
        ledger.as_custody(read)
    };
    let (mut handled, admitted) = match admission {
        Ok((cut, closed, state, result)) => {
            (inbox.pending_intents, inbox.reserve_cursor, inbox.live_cancels) = state;
            // Both submission paths append in durable WAL sequence order.
            let folded = inbox.pending_intents.partition_point(|intent| intent.seq < cut);
            inbox.pending_intents.drain(..folded);
            inbox.last_custody_cut = inbox.last_custody_cut.max(cut);
            inbox.last_reading_cut = inbox.last_reading_cut.max(cut);
            for key in closed {
                if inbox.live_cancels.get(&key).is_some_and(|order| order.enter_intent_seq < cut) {
                    inbox.live_cancels.remove(&key);
                    ledger.guards().release(&key.0, &key.2);
                }
            }
            let result = match result {
                Ok(result) => result,
                Err(reason) => {
                    let _ = pending.reply(false, reason);
                    return;
                }
            };
            match result {
                Ok(admitted) => admitted,
                Err(Refusal {
                    account: Some(account),
                    reason,
                }) => {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        &account,
                        &reason,
                        &mut inbox.pending_intents,
                    );
                    return;
                }
                Err(Refusal {
                    account: None,
                    reason,
                }) => {
                    let _ = pending.reply(false, &reason);
                    return;
                }
            }
        }
        Err(Ended) => {
            stop.trigger("order_boundary_ledger_ended");
            let _ = pending.reply(false, "ledger_ended");
            return;
        }
    };
    let Some(deadline_instant) = asked_at
        .1
        .checked_add(Duration::from_nanos(admitted.remaining_ns))
    else {
        let _ = pending.reply(false, "invalid_deadline");
        return;
    };
    let Admitted {
        cut: admitted_cut,
        remaining_ns: _,
        method,
        target,
        worst_debit: debit_str,
        worst_loss: loss_str,
        asset: asset_code,
        deadline_monotonic_ns: deadline_mono,
        account,
        endpoint: ep_cfg,
        host: resolved_host,
        cancel: is_cancel,
        effective_debit,
        listing_code,
        position,
        mut liquidity,
        cell_witness,
        broker_cancel,
    } = admitted;
    let (owned_method, owned_target, owned_account) = (method, target, account);
    let (method, target, account) = (owned_method.as_str(), owned_target.as_str(), owned_account.as_str());
    // The reading holds every receipt before its cut. If a decoder refused one of this origin's
    // in this run, the state lacks what that receipt said about this origin, and no new order
    // goes to it; a cancel only lowers what is at risk there and still goes. Other origins'
    // orders are read on state the gap does not touch.
    if !is_cancel {
        if let Some(refused) = ledger.undecoded(origin) {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                &format!(
                    "undecoded_receipt {} on {}: {}",
                    refused.seq.0, refused.channel, refused.reason
                ),
                &mut inbox.pending_intents,
            );
            return;
        }
    }

    let priority = if is_cancel {
        Priority::CancelHedge
    } else {
        Priority::OrderSubmit
    };
    match governor.order_wait(origin, priority) {
        Ok(None) => {}
        Ok(Some(wait)) => {
            let ready = Instant::now() + wait;
            if ready >= deadline_instant {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "deadline_expired_in_rate_governor",
                    &mut inbox.pending_intents,
                );
            } else {
                inbox.deferred.push((ready, priority, pending));
            }
            return;
        }
        Err(err) => {
            let _ = pending.reply(false, err);
            return;
        }
    }
    let http_connection = if matches!(ep_cfg.transport, OrderTransport::Http1Tls) {
        let (host, port) = split_host_port(&resolved_host, 443);
        if lane.full() {
            let _ = pending.reply(false, "http_capacity_exhausted");
            return;
        }
        let purpose = if is_cancel {
            Purpose::Cancel
        } else {
            Purpose::Order
        };
        match http_pool.take(origin, host, port, purpose) {
            Ok(Some(conn)) => Some(conn),
            Ok(None) => {
                inbox
                    .connecting
                    .push((deadline_instant, origin.into(), purpose, pending));
                return;
            }
            Err(e) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    &format!("connect_failed: {e}"),
                    &mut inbox.pending_intents,
                );
                return;
            }
        }
    } else {
        None
    };

    // For `TwsProto`, lazily connect the persistent TWS session ONLY after all local custody
    // gates have passed, and verify the live broker `ManagedAccounts` matches `account` pre-WAL!
    if matches!(ep_cfg.transport, OrderTransport::TwsProto) {
        let mut ack_ch = "tws";
        if let Some(ch) = ep_cfg.ack_channel.as_deref() {
            ack_ch = ch;
        }
        if !inbox.broker.live.contains_key(&resolved_host) {
            let ctx = broker::SetupContext {
                cfg: tws_cfg.cloned(),
                writer: writer.clone(),
                stop: stop.clone(),
                wake: broker_wake.clone(),
            };
            match inbox.broker.connect(&resolved_host, origin, ack_ch, ctx) {
                Ok(()) => inbox
                    .broker
                    .waiting
                    .push((deadline_instant, resolved_host, pending)),
                Err(e) => {
                    let _ = pending.reply(false, &format!("tws_connector: {e}"));
                }
            }
            return;
        }
        let sess = &inbox.broker.live[&resolved_host];
        if sess.origin != origin
            || sess.channel != ack_ch
            || sess.broken
            || inbox.broker.submit_count() >= inbox.limit
        {
            let _ = pending.reply(false, "tws_session_or_capacity");
            return;
        }
        let live_acct = &sess.account;
        if account.is_empty() || live_acct != account {
            let _ = pending.reply(false, "account_mismatch");
            return;
        }
    }

    // For `TwsProto` cancels, pre-resolve the numeric TWS `order_id` BEFORE WAL write so invalid
    // cancel IDs fail cleanly as `PreSendRefused` without writing an intent!
    let resolved_tws_cancel_id: Option<i32> =
        if matches!(ep_cfg.transport, OrderTransport::TwsProto) && is_cancel {
            let Some(Ok(oid)) = broker_cancel
                .flatten()
                .as_deref()
                .map(str::parse::<i32>)
            else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "invalid_tws_cancel_order_id",
                    &mut inbox.pending_intents,
                );
                return;
            };
            if inbox.broker.live[&resolved_host]
                .pending
                .contains_key(&(oid, true))
            {
                let _ = pending.reply(false, "cancel_already_pending");
                return;
            }
            Some(oid)
        } else {
            None
        };

    // Collect explicit evidence dependencies cited by the caller (if any) so rolling retention
    // preserves the exact frames supporting this order decision verbatim.
    let mut evidence_seqs: Vec<Seq> = match &mut liquidity {
        Some(admission) => std::mem::take(&mut admission.evidence_seqs),
        None => Vec::new(), // A cancel consumes no new displayed liquidity.
    };
    let conditional = match &handled {
        HandledSubmission::Prepared(prep) => prep.authorized.clone().filter(|order| !order.reads.is_empty()),
        #[cfg(test)]
        HandledSubmission::Wire(_) => None,
    };
    let market_check = if let Some(order) = conditional {
        let Some(slot) = &prepared else {
            let _ = pending.reply(false, "grant_not_prepared");
            return;
        };
        let mut refreshed = (*order).clone();
        if let Err(reason) = slot.market.refresh_and_validate(
            &mut refreshed,
            shm_target_cell.as_ref(),
            run_id,
            clock::now().monotonic_ns,
        ) {
            let _ = pending.reply(false, reason);
            return;
        }
        if !exercise::target_matches(&refreshed, cell_witness.as_ref()) {
            let _ = pending.reply(false, "market_target_mismatch");
            return;
        }
        if let Err(reason) = slot.pin_receipts(&refreshed.reads, &mut evidence_seqs) {
            let _ = pending.reply(false, reason);
            return;
        }
        let refreshed = Arc::new(refreshed);
        match &mut handled {
            HandledSubmission::Prepared(prep) => {
                prep.authorized = Some(Arc::clone(&refreshed));
            }
            #[cfg(test)]
            HandledSubmission::Wire(_) => {}
        }
        Some(refreshed)
    } else {
        None
    };
    #[cfg(test)]
    if let HandledSubmission::Wire(req) = &handled {
        if let Some(raw_deps) = req.get("evidence_seqs") {
            let Some(arr) = raw_deps.as_array() else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "invalid_evidence_seqs",
                    &mut inbox.pending_intents,
                );
                return;
            };
            for item in arr {
                let Some(n) = item.as_u64() else {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        "invalid_evidence_seqs",
                        &mut inbox.pending_intents,
                    );
                    return;
                };
                let s = Seq(n);
                if !evidence_seqs.contains(&s) {
                    evidence_seqs.push(s);
                }
            }
        }
    }

    // 1. Write-ahead F_FULLFSYNC durable typed intent (plus evidence pins) BEFORE touching wire!
    let broker_client = inbox.broker.sessions.get(&resolved_host).map(|(_, client)| *client);
    let cancel_target_client = if is_cancel {
        match &handled {
            HandledSubmission::Prepared(prep) => prep.cancel_client_order_id.clone(),
            #[cfg(test)]
            HandledSubmission::Wire(req) => req
                .get("cancel_client_order_id")
                .and_then(Value::as_str)
                .map(str::to_owned),
        }
    } else {
        None
    };
    let cancel_native_id = if is_cancel {
        match &handled {
            HandledSubmission::Prepared(prep) => prep.cancel_order_ids.first().cloned(),
            #[cfg(test)]
            HandledSubmission::Wire(_) => extract_endpoint_id_param(&ep_cfg, method, target).map(str::to_owned),
        }
    } else {
        None
    };
    let quote_receipt = codec::order_wire::quote_form(&ep_cfg, method, target).map(|form| form.receipt.clone());
    let ticket_cancel = if quote_receipt.is_some() {
        let compiled = liquidity.as_ref().and_then(|checked| checked.reservation.solicitation.as_deref())
            .ok_or_else(|| "missing RFQ reservation".to_owned())
            .and_then(|rfq| CancelTemplate::quote(&ep_cfg, rfq));
        match compiled {
            Ok(template) => Some(template),
            Err(reason) => {
                refuse_pre_send(
                    pending, writer, stop, client_order_id, origin, account, &reason,
                    &mut inbox.pending_intents,
                );
                return;
            }
        }
    } else {
        None
    };
    let intent_meta = match &handled {
        HandledSubmission::Prepared(prep) => match write_prepared_wal_bytes(
            prep,
            is_cancel,
            liquidity.as_ref(),
            admitted_cut,
            asked_at.0.wall_ns,
            asked_at.0.monotonic_ns,
            &resolved_host,
            broker_client,
            cell_witness,
        ) {
            Ok(bytes) => bytes,
            Err(reason) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    &reason,
                    &mut inbox.pending_intents,
                );
                return;
            }
        },
        #[cfg(test)]
        HandledSubmission::Wire(req) => {
            let mut intent_meta = json!({
                "method": method,
                "target": target,
                "body": req.get("body"),
            });
            if let Some(admission) = &liquidity {
                match admission.encoded() {
                    Ok(reservation) => intent_meta["liquidity"] = reservation,
                    Err(reason) => {
                        refuse_pre_send(
                            pending,
                            writer,
                            stop,
                            client_order_id,
                            origin,
                            account,
                            &reason,
                            &mut inbox.pending_intents,
                        );
                        return;
                    }
                }
            }
            if is_cancel {
                if let Some(client) = req.get("cancel_client_order_id").and_then(Value::as_str) {
                    intent_meta["cancel_client_order_id"] = json!(client);
                }
                let mut targets = Vec::new();
                if let Some(target_id) = extract_endpoint_id_param(&ep_cfg, method, target) {
                    targets.push(target_id);
                }
                if let Some(ids) = req
                    .get("body")
                    .and_then(|b| b.get("order_ids"))
                    .and_then(Value::as_array)
                {
                    targets.extend(ids.iter().filter_map(Value::as_str));
                }
                if !targets.is_empty() {
                    intent_meta["cancel_order_ids"] = json!(targets);
                }
            }
            if let Some(decision) = req.get("decision") {
                intent_meta["decision"] = decision.clone();
            }
            if let Some(declared) = req.get("post_cancel_encumbrance").filter(|v| !v.is_null()) {
                intent_meta["post_cancel_encumbrance"] = declared.clone();
            }
            intent_meta["admitted"] = json!(audit::Reading {
                cut: admitted_cut,
                wall_ns: asked_at.0.wall_ns,
                monotonic_ns: asked_at.0.monotonic_ns,
                host: resolved_host.clone(),
                broker_client,
                cell_witness,
            });
            intent_meta.to_string().into_bytes()
        }
    };
    let payload_sha256 = prepared.as_ref().map(|_| tape::blob::sha256_bytes(&intent_meta));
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
    // Serialize the grant consumption and WAL with publication. No request
    // spends a grant while waiting on a socket, a quota permit or the fold.
    let mut publication = None;
    let append = match &handled {
        HandledSubmission::Prepared(prep) if prep.decision.is_some() => {
            let Ok(mut current) = inbox.grants.try_lock() else {
                let _ = pending.reply(false, "decision_publication_in_progress");
                return;
            };
            let Some(request) = prep.authorized.as_ref() else {
                let _ = pending.reply(false, "invalid_authorized_request");
                return;
            };
            let Some(slot) = &prepared else {
                let _ = pending.reply(false, "grant_not_prepared");
                return;
            };
            // consume_live checks the current joint certificate under
            // this same lock, including any expected reservation transfer.
            let consumed = if use_custody_grant {
                current.consume_scaled_contingent(request, slot.identity, clock::now().monotonic_ns)
            } else {
                match current.consume_live(request, slot, clock::now().monotonic_ns) {
                    Err("funding_changed_before_commit" | "reservation_advancing")
                        if slot.has_pool() =>
                    {
                        // A sibling order's `OrderSubmitted` just invalidated the pool's prior
                        // `FundingRevision`; wait for custody to finish `Pool::advance` through
                        // the committed WAL frontier and re-verify under the exact kernel once.
                        drop(current);
                        if ledger.view_at(tape::record::Seq(0), |_| ()).is_err() {
                            let _ = pending.reply(false, "custody_ledger_ended");
                            return;
                        }
                        current = match inbox.grants.try_lock() {
                            Ok(guard) => guard,
                            Err(_) => {
                                let _ = pending.reply(false, "decision_publication_in_progress");
                                return;
                            }
                        };
                        current.consume_live(request, slot, clock::now().monotonic_ns)
                    }
                    other => other,
                }
            };
            if let Err(reason) = consumed {
                let _ = pending.reply(false, reason);
                return;
            }
            if !is_cancel {
                publication = Some(current.validity_for_order(client_order_id));
            }
            if !is_cancel {
                if let Some(staged) = staged_wal.as_deref_mut() {
                    drop(current);
                    inbox.pending_intents.push(PendingIntent {
                        seq: u64::MAX,
                        origin: origin.to_owned(),
                        account: account.to_owned(),
                        client_order_id: client_order_id.to_owned(),
                        asset: Asset::of(Scoped::of(b"asset", asset_code.as_bytes())),
                        worst_debit: effective_debit,
                        listing_code: listing_code.clone(),
                        position,
                        liquidity: liquidity.map(|checked| checked.reservation),
                        released: false,
                        acted: false,
                    });
                    let order = AwaitingDurability {
                        payload_sha256,
                        pending, source, handled, owned_method, owned_target, owned_account,
                        listing_code, asset_code, ep_cfg, resolved_host,
                        is_cancel, priority, deadline_instant, deadline_mono,
                        http_connection, prepared, target_sequence, market_check,
                        publication, quote_receipt, ticket_cancel, cancel_target_client,
                        cancel_native_id, broker_client, resolved_tws_cancel_id,
                    };
                    staged.push(StagedWal {
                        intent,
                        evidence_seqs,
                        order,
                    });
                    return;
                }
            }
            if let Some(staged) = staged_wal.as_deref_mut() {
                if !staged.is_empty() {
                    wal_worker.submit_batch(std::mem::take(staged));
                }
            }
            let append = writer.append_durable_with_deps(intent, &evidence_seqs);
            if let Ok(env) = &append {
                current.note_intent(origin, env.seq);
            }
            append
        }
        HandledSubmission::Prepared(_) if is_cancel => {
            if let Some(staged) = staged_wal.as_deref_mut() {
                if !staged.is_empty() {
                    wal_worker.submit_batch(std::mem::take(staged));
                }
            }
            writer.append_durable_with_deps(intent, &evidence_seqs)
        }
        HandledSubmission::Prepared(prep) => {
            if let Some(staged) = staged_wal {
                if !staged.is_empty() {
                    wal_worker.submit_batch(std::mem::take(staged));
                }
            }
            if !renewed && prep.funding.as_ref().is_some_and(|proof| !proof.current()) {
                if let Some((conn, guard)) = http_connection {
                    let (host, port) = split_host_port(&resolved_host, 443);
                    http_pool.put_back(origin, host, port, conn, guard);
                }
                *refresh = Some((pending, DirectReservation {
                    wire: Arc::clone(&prep.prepared), account: owned_account, host: resolved_host,
                }, contingent_filled));
                return;
            }
            let Ok(mut current) = inbox.grants.try_lock() else {
                let _ = pending.reply(false, "decision_publication_in_progress");
                return;
            };
            if let Err(reason) = current.check_direct(client_order_id, prep.rights.as_ref()) {
                let _ = pending.reply(false, reason);
                return;
            }
            if let Err(reason) = prep.direct.as_ref().ok_or("direct_proof_missing").and_then(|proof| proof.check()) {
                let _ = pending.reply(false, reason);
                return;
            }
            if !prep.funding.as_ref().is_some_and(view::state::FundingRevision::current) {
                let _ = pending.reply(false, "funding_changed_before_commit");
                return;
            }
            let append = writer.append_durable_with_deps(intent, &evidence_seqs);
            if let Ok(env) = &append {
                current.note_intent(origin, env.seq);
            }
            append
        }
        #[cfg(test)]
        HandledSubmission::Wire(_) => writer.append_durable_with_deps(intent, &evidence_seqs),
    };
    let intent_seq = match append {
        Ok(env) => env.seq.0,
        Err(err) => {
            eprintln!("capture: WAL OrderIntent F_FULLFSYNC failed: {err}");
            stop.trigger("wal_fsync_failed");
            let _ = pending.reply(false, "wal_fsync_failed");
            return;
        }
    };
    inbox.pending_intents.push(PendingIntent {
        seq: intent_seq,
        origin: origin.to_owned(),
        account: account.to_owned(),
        client_order_id: client_order_id.to_owned(),
        asset: Asset::of(Scoped::of(b"asset", asset_code.as_bytes())),
        worst_debit: effective_debit,
        listing_code: listing_code.clone(),
        position,
        liquidity: liquidity.map(|checked| checked.reservation),
        released: is_cancel,
        acted: false,
    });
    // A cancel WAL is not proof of cancellation. Only the matching response
    // or the keeper's terminal state can retire the resting order's guard.

    let receipt = prepared.as_ref().zip(payload_sha256).map(|(slot, payload_sha256)| DurableIntent {
        seq: intent_seq, identity: slot.identity, payload_sha256,
    });
    let order = AwaitingDurability {
        payload_sha256,
        pending, source, handled, owned_method, owned_target, owned_account,
        listing_code, asset_code, ep_cfg, resolved_host,
        is_cancel, priority, deadline_instant, deadline_mono,
        http_connection, prepared, target_sequence, market_check,
        publication, quote_receipt, ticket_cancel, cancel_target_client,
        cancel_native_id, broker_client, resolved_tws_cancel_id,
    };
    dispatch_committed(order, intent_seq, ledger, writer, creds, governor, stop, run_id, lane, inbox, receipt);
}

/// Created by custody only after the ordered intent is durable. Dispatch
/// consumes this receipt once, before signing or touching either transport.
struct DurableIntent {
    seq: u64,
    identity: intake::execution::ExerciseId,
    payload_sha256: [u8; 32],
}

impl DurableIntent {
    fn verify(
        receipt: Option<Self>,
        seq: u64,
        slot: Option<&prepare::Slot>,
        expected: Option<[u8; 32]>,
    ) -> Result<(), &'static str> {
        match (slot, expected, receipt) {
            (None, None, None) => Ok(()),
            (Some(slot), Some(digest), Some(proof))
                if proof.seq == seq && proof.identity == slot.identity && proof.payload_sha256 == digest => Ok(()),
            _ => Err("durable_intent_mismatch"),
        }
    }
}

struct StagedWal {
    intent: Record,
    evidence_seqs: Vec<Seq>,
    order: AwaitingDurability,
}

struct WalDone {
    orders: Vec<AwaitingDurability>,
    result: io::Result<Vec<tape::record::Envelope>>,
}

/// Dedicated async WAL durability worker: moves `sync_data()` completely off the `orders`
/// boundary thread, automatically group-committing everything queued during the previous
/// sync and waking the boundary immediately on completion so `guard_cancel`s and contingent
/// hedges never block on disk durability.
struct WalWorker {
    tx: Option<mpsc::Sender<Vec<StagedWal>>>,
    done_rx: mpsc::Receiver<WalDone>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl WalWorker {
    fn spawn(writer: Arc<TapeWriter>, wake: wire::poll::WakeHandle) -> Result<Self, String> {
        let (tx, rx) = mpsc::channel::<Vec<StagedWal>>();
        let (done_tx, done_rx) = mpsc::channel::<WalDone>();
        let thread = std::thread::Builder::new()
            .name("orders-wal".into())
            .spawn(move || {
                // classified(measured_machine): bound dynamic group-commit batch while keeping tail latency sub-ms
                const MAX_GROUP_COMMIT: usize = 128;
                while let Ok(mut batch) = rx.recv() {
                    while batch.len() < MAX_GROUP_COMMIT {
                        match rx.try_recv() {
                            Ok(more) => batch.extend(more),
                            Err(
                                mpsc::TryRecvError::Empty | mpsc::TryRecvError::Disconnected,
                            ) => break,
                        }
                    }
                    let mut records = Vec::with_capacity(batch.len());
                    let mut orders = Vec::with_capacity(batch.len());
                    for item in batch {
                        records.push((item.intent, item.evidence_seqs));
                        orders.push(item.order);
                    }
                    let result = writer.append_batch_durable_with_deps(records);
                    if done_tx.send(WalDone { orders, result }).is_err() {
                        break;
                    }
                    let _ = wake.wake();
                }
            })
            .map_err(|err| format!("spawn orders-wal worker: {err}"))?;
        Ok(Self {
            tx: Some(tx),
            done_rx,
            thread: Some(thread),
        })
    }

    fn submit_batch(&self, batch: Vec<StagedWal>) {
        if batch.is_empty() {
            return;
        }
        if let Some(tx) = &self.tx {
            let _ = tx.send(batch);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn handle_done(
        done: WalDone,
        ledger: &Ledger,
        writer: &Arc<TapeWriter>,
        creds: &Credentials,
        governor: &RateGovernor,
        stop: &StopSignal,
        run_id: u64,
        lane: &mut http::Lane,
        inbox: &mut OrderInbox,
    ) {
        let committed = match done.result {
            Ok(envs) => envs,
            Err(err) => {
                eprintln!("capture: WAL OrderIntent batch F_FULLFSYNC failed: {err}");
                stop.trigger("wal_fsync_failed");
                for order in done.orders {
                    let _ = order.pending.reply(false, "wal_fsync_failed");
                }
                return;
            }
        };
        if !committed.is_empty() {
            if let Ok(mut current) = inbox.grants.lock() {
                for env in &committed {
                    if let Record::OrderIntent { origin, .. } = &env.record {
                        current.note_intent(origin, env.seq);
                    }
                }
            }
        }
        for (order, env) in done.orders.into_iter().zip(committed) {
            let intent_seq = env.seq.0;
            let client_id = order.source.parts().0.to_owned();
            if let Some(pending_intent) = inbox
                .pending_intents
                .iter_mut()
                .rev()
                .find(|p| p.seq == u64::MAX && p.client_order_id == client_id)
            {
                pending_intent.seq = intent_seq;
            }
            let receipt = order
                .prepared
                .as_ref()
                .zip(order.payload_sha256)
                .map(|(slot, payload_sha256)| DurableIntent {
                    seq: intent_seq,
                    identity: slot.identity,
                    payload_sha256,
                });
            dispatch_committed(
                order, intent_seq, ledger, writer, creds, governor, stop, run_id, lane, inbox, receipt,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn drain_completed(
        &self,
        ledger: &Ledger,
        writer: &Arc<TapeWriter>,
        creds: &Credentials,
        governor: &RateGovernor,
        stop: &StopSignal,
        run_id: u64,
        lane: &mut http::Lane,
        inbox: &mut OrderInbox,
    ) {
        while let Ok(done) = self.done_rx.try_recv() {
            Self::handle_done(
                done, ledger, writer, creds, governor, stop, run_id, lane, inbox,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn shutdown(
        mut self,
        ledger: &Ledger,
        writer: &Arc<TapeWriter>,
        creds: &Credentials,
        governor: &RateGovernor,
        stop: &StopSignal,
        run_id: u64,
        lane: &mut http::Lane,
        inbox: &mut OrderInbox,
    ) {
        drop(self.tx.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
        while let Ok(done) = self.done_rx.try_recv() {
            Self::handle_done(
                done, ledger, writer, creds, governor, stop, run_id, lane, inbox,
            );
        }
    }
}

impl Drop for WalWorker {
    fn drop(&mut self) {
        drop(self.tx.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// Own the socket, native request and original authority together across the durability boundary.
struct AwaitingDurability {
    payload_sha256: Option<[u8; 32]>,
    pending: PendingSubmission,
    source: Asked,
    handled: HandledSubmission,
    owned_method: String,
    owned_target: String,
    owned_account: String,
    listing_code: Option<String>,
    asset_code: String,
    ep_cfg: OrderEndpointConfig,
    resolved_host: String,
    is_cancel: bool,
    priority: Priority,
    deadline_instant: Instant,
    deadline_mono: u64,
    http_connection: Option<(HttpConnection, HandleGuard)>,
    prepared: Option<Arc<prepare::Slot>>,
    target_sequence: Option<u64>,
    market_check: Option<Arc<view::Exercise>>,
    publication: Option<std::sync::Weak<()>>,
    quote_receipt: Option<String>,
    ticket_cancel: Option<CancelTemplate>,
    cancel_target_client: Option<String>,
    cancel_native_id: Option<String>,
    broker_client: Option<u32>,
    resolved_tws_cancel_id: Option<i32>,
}

#[allow(clippy::too_many_arguments)]
fn dispatch_committed(
    order: AwaitingDurability,
    intent_seq: u64,
    ledger: &Ledger,
    writer: &Arc<TapeWriter>,
    creds: &Credentials,
    governor: &RateGovernor,
    stop: &StopSignal,
    run_id: u64,
    lane: &mut http::Lane,
    inbox: &mut OrderInbox,
    receipt: Option<DurableIntent>,
) {
    let AwaitingDurability {
        payload_sha256,
        pending, source, handled, owned_method, owned_target, owned_account,
        listing_code, asset_code, ep_cfg, resolved_host,
        is_cancel, priority, deadline_instant, deadline_mono,
        http_connection, prepared, target_sequence, market_check,
        publication, quote_receipt, ticket_cancel, cancel_target_client,
        cancel_native_id, broker_client, resolved_tws_cancel_id,
    } = order;
    let (client_order_id, origin, guards) = source.parts();
    let request_guards = guards.iter().cloned();
    let (method, target, account) = (owned_method.as_str(), owned_target.as_str(), owned_account.as_str());
    if let Err(reason) = DurableIntent::verify(receipt, intent_seq, prepared.as_deref(), payload_sha256) {
        refuse_pre_send(
            pending, writer, stop, client_order_id, origin, account, reason, &mut inbox.pending_intents,
        );
        return;
    }
    // The socket was obtained before the WAL. Never sign an expired intent.
    if Instant::now() >= deadline_instant {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "deadline_expired_after_wal",
            &mut inbox.pending_intents,
        );
        return;
    }
    if !is_cancel {
        if let Some(sem) = source.semantic_guard() {
            if let Err(reason) = ledger.guards().check_semantic_pre_send(sem, clock::now().wall_ns) {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    reason,
                    &mut inbox.pending_intents,
                );
                return;
            }
        }
    }

    // 3. Dispatch strictly by the venue's declared `OrderTransport` (zero venue-name switches!).
    let mut probe = WriteProbe::new(
        || clock::now().monotonic_ns,
        deadline_mono,
        deadline_instant,
    );
    let direct = match &handled {
        HandledSubmission::Prepared(prep) => prep.direct.clone(),
        #[cfg(test)]
        HandledSubmission::Wire(_) => None,
    };
    if let Some(proof) = direct {
        probe.before_write(move || proof.check_dispatch().map_err(io::Error::other));
    } else if let Some(active) = publication {
        probe.before_write(move || {
            if let Some(slot) = &prepared {
                slot.check_dispatch().map_err(io::Error::other)?;
                slot.market.verify_target(target_sequence).map_err(io::Error::other)?;
                if let Some(exercise) = &market_check {
                    slot.market.validate_live(exercise, run_id, clock::now().monotonic_ns)
                        .map_err(io::Error::other)?;
                }
            }
            if active.strong_count() == 0 {
                return Err(io::Error::other("decision_superseded"));
            }
            Ok(())
        });
    }
    let (status, accepted, detail, ack_frames): (
        DispatchStatus,
        bool,
        String,
        Vec<(u16, Vec<u8>)>,
    ) = match ep_cfg.transport {
        OrderTransport::Http1Tls => {
            let signer = creds.get(origin).expect("verified pre-WAL");
            #[cfg(test)]
            let wire_body_owned;
            let body_opt: Option<&[u8]> = match &handled {
                HandledSubmission::Prepared(prep) => {
                    if prep.body_bytes.is_empty() {
                        None
                    } else {
                        Some(prep.body_bytes.as_slice())
                    }
                }
                #[cfg(test)]
                HandledSubmission::Wire(req) => {
                    wire_body_owned = match req.get("body") {
                        Some(b) if !b.is_null() => b.to_string().into_bytes(),
                        _ => Vec::new(),
                    };
                    if wire_body_owned.is_empty() {
                        None
                    } else {
                        Some(wire_body_owned.as_slice())
                    }
                }
            };
            let (connect_host, connect_port) = split_host_port(&resolved_host, 443);
            let Ok(mut headers) = signer.sign_request(method, connect_host, target) else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "signing_failed",
                    &mut inbox.pending_intents,
                );
                return;
            };
            headers.push(Header::plain("Content-Type", "application/json"));

            let (conn, handle_guard) = http_connection.expect("HTTP transport prepared before WAL");
            let send = governor.write_order(origin, priority, deadline_instant, stop, || {
                conn.start_order(method, target, &headers, body_opt, stop.flag(), &mut probe)
            });
            match send {
                Ok(Ok(socket)) => {
                    if !is_cancel && (ticket_cancel.is_some() || !ep_cfg.reply_order_id_path.is_empty()) {
                        let cancel_template = ticket_cancel.or_else(|| match CancelTemplate::compile(&ep_cfg) {
                            Ok(tpl) => Some(tpl),
                            Err(err) => {
                                eprintln!(
                                    "capture: cancel template precompile skipped for {origin}: {err}"
                                );
                                None
                            }
                        });
                        let key = (origin.to_owned(), account.to_owned(), client_order_id.to_owned());
                        inbox.reserve_cursor.register(intent_seq, key.clone());
                        inbox.live_cancels.insert(
                            key,
                            CachedLiveOrder {
                                origin: origin.to_owned(),
                                account: account.to_owned(),
                                client_order_id: client_order_id.to_owned(),
                                asset: asset_code.to_owned(),
                                listing_code,
                                host: resolved_host.clone(),
                                endpoint: ep_cfg.clone(),
                                cancel_template,
                                enter_intent_seq: intent_seq,
                                broker_client,
                                state: CachedOrderState::PendingAck {
                                    cancel_on_ack: None,
                                },
                            },
                        );
                        for guard in request_guards {
                            ledger.guards().register(Guarded {
                                client_order_id: client_order_id.to_owned(),
                                origin: origin.to_owned(),
                                account: account.to_owned(),
                                guard,
                            });
                        }
                        if let Some(sem) = source.semantic_guard() {
                            ledger.guards().register_semantic(
                                client_order_id.to_owned(),
                                origin.to_owned(),
                                account.to_owned(),
                                sem.clone(),
                            );
                        }
                    }
                    let dispatch = Dispatch {
                        pending: Some(pending),
                        client_order_id: client_order_id.into(),
                        origin: origin.into(),
                        account: account.into(),
                        host: connect_host.into(),
                        port: connect_port,
                        quote_receipt,
                        ack_channel: ep_cfg.ack_channel.clone(),
                        reply_order_id_path: ep_cfg.reply_order_id_path.clone(),
                        cancel_native_id,
                        run_id,
                        intent_seq,
                        probe,
                        is_cancel,
                        cancel_target_client,
                    };
                    lane.enqueue(
                        dispatch,
                        http::Read {
                            seq: intent_seq,
                            origin: origin.into(),
                            socket,
                            guard: handle_guard,
                            until: Instant::now() + http::RESPONSE_LIMIT,
                        },
                        stop,
                    );
                    return;
                }
                Ok(Err(err)) if probe.attempt().is_some() => uncertain(&err.to_string()),
                Ok(Err(err)) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    format!("pre_send_refused: {err}"),
                    Vec::new(),
                ),
                Err(reason) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    reason.into(),
                    Vec::new(),
                ),
            }
        }
        OrderTransport::TwsProto => {
            let Some(sess) = inbox.broker.live.get_mut(&resolved_host) else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "tws_session_missing",
                    &mut inbox.pending_intents,
                );
                return;
            };
            let (tws_order_id, wire_res) = if is_cancel {
                let oid = resolved_tws_cancel_id.expect("pre-resolved pre-WAL");
                (
                    oid,
                    TwsRequest::CancelOrder { order_id: oid }.to_v228_payload(),
                )
            } else {
                let oid = sess.alloc_order_id();
                let built = match &handled {
                    HandledSubmission::Prepared(prep) => {
                        if prep.body_bytes.is_empty() {
                            Err("missing_order_body")
                        } else {
                            place_order_from_wire_bytes(
                                oid,
                                account,
                                client_order_id,
                                &prep.body_bytes,
                            )
                        }
                    }
                    #[cfg(test)]
                    HandledSubmission::Wire(req) => match req.get("body") {
                        Some(raw_body) => {
                            place_order_from_wire_json(oid, account, client_order_id, raw_body)
                        }
                        None => Err("missing_order_body"),
                    },
                };
                match built {
                    Ok(tws_req) => (oid, tws_req.to_v228_payload()),
                    Err(reason) => {
                        refuse_pre_send(
                            pending,
                            writer,
                            stop,
                            client_order_id,
                            origin,
                            account,
                            reason,
                            &mut inbox.pending_intents,
                        );
                        return;
                    }
                }
            };
            let wire_payload = match wire_res {
                Ok(b) => b,
                Err(err) => {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        &format!("tws_encode_failed: {err}"),
                        &mut inbox.pending_intents,
                    );
                    return;
                }
            };
            // Re-check monotonic deadline IMMEDIATELY before writing the first byte to the socket.
            if Instant::now() >= deadline_instant {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "deadline_expired_before_write",
                    &mut inbox.pending_intents,
                );
                return;
            }
            if sess.pending.contains_key(&(tws_order_id, is_cancel)) {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "repeated_broker_id",
                    &mut inbox.pending_intents,
                );
                return;
            }
            match governor.write_order(origin, priority, deadline_instant, stop, || {
                sess.conn
                    .send_frame_tracked(&wire_payload, stop.flag(), &mut probe)
            }) {
                Ok(Ok(())) => {
                    let dispatch = Dispatch {
                        pending: Some(pending),
                        client_order_id: client_order_id.into(),
                        origin: origin.into(),
                        account: account.into(),
                        host: resolved_host.clone(),
                        port: 0,
                        quote_receipt,
                        ack_channel: ep_cfg.ack_channel.clone(),
                        reply_order_id_path: ep_cfg.reply_order_id_path.clone(),
                        cancel_native_id,
                        run_id,
                        intent_seq,
                        probe,
                        is_cancel,
                        cancel_target_client,
                    };
                    sess.pending.insert(
                        (tws_order_id, is_cancel),
                        // classified(measured_machine): IBKR TWS order/cancel acknowledgment deadline
                        (Instant::now() + Duration::from_secs(5), dispatch),
                    );
                    if !is_cancel {
                        let cancel_template = match CancelTemplate::compile(&ep_cfg) {
                            Ok(tpl) => Some(tpl),
                            Err(err) => {
                                eprintln!(
                                    "capture: cancel template precompile skipped for {origin}: {err}"
                                );
                                None
                            }
                        };
                        let key = (origin.to_owned(), account.to_owned(), client_order_id.to_owned());
                        inbox.reserve_cursor.register(intent_seq, key.clone());
                        inbox.live_cancels.insert(
                            key,
                            CachedLiveOrder {
                                origin: origin.to_owned(),
                                account: account.to_owned(),
                                client_order_id: client_order_id.to_owned(),
                                asset: asset_code.to_owned(),
                                listing_code,
                                host: resolved_host,
                                endpoint: ep_cfg.clone(),
                                cancel_template,
                                enter_intent_seq: intent_seq,
                                broker_client,
                                state: CachedOrderState::Ready {
                                    venue_order_id: tws_order_id.to_string(),
                                    ack_seq: intent_seq,
                                    tws_order_id: Some(tws_order_id),
                                },
                            },
                        );
                        for guard in request_guards {
                            ledger.guards().register(Guarded {
                                client_order_id: client_order_id.to_owned(),
                                origin: origin.to_owned(),
                                account: account.to_owned(),
                                guard,
                            });
                        }
                        if let Some(sem) = source.semantic_guard() {
                            ledger.guards().register_semantic(
                                client_order_id.to_owned(),
                                origin.to_owned(),
                                account.to_owned(),
                                sem.clone(),
                            );
                        }
                    }
                    return;
                }
                Ok(Err(err)) if probe.attempt().is_some() => {
                    sess.broken = true;
                    uncertain(&format!("tws_send: {err}"))
                }
                Ok(Err(err)) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    format!("tws_pre_send: {err}"),
                    vec![],
                ),
                Err(reason) => (DispatchStatus::PreSendRefused, false, reason.into(), vec![]),
            }
        }
    };

    let finished = Dispatch {
        pending: Some(pending),
        client_order_id: client_order_id.into(),
        origin: origin.into(),
        account: account.into(),
        host: resolved_host,
        port: 0,
        quote_receipt,
        ack_channel: ep_cfg.ack_channel.clone(),
        reply_order_id_path: ep_cfg.reply_order_id_path.clone(),
        cancel_native_id,
        run_id,
        intent_seq,
        probe,
        is_cancel,
        cancel_target_client,
    }
    .finish(
        (status, accepted, detail, ack_frames),
        None,
        writer,
        stop,
        ledger,
        &mut inbox.pending_intents,
    );
    inbox.on_dispatch_finished(finished, None, ledger.guards(), ledger.contingent());
}

/// Drain every ready breached order from `inbox.pending_guard_cancels`, firing cancels on the
/// dedicated cancel channel with **zero fold read**.
#[allow(clippy::too_many_arguments)]
fn drain_guard_cancels(
    writer: &Arc<TapeWriter>,
    creds: &Credentials,
    http_pool: &mut OrderHttpPool,
    governor: &RateGovernor,
    stop: &StopSignal,
    run_id: u64,
    lane: &mut http::Lane,
    inbox: &mut OrderInbox,
    ledger: &Ledger,
) {
    let now = Instant::now();
    let count = inbox.pending_guard_cancels.len();
    for _ in 0..count {
        let Some((ready_at, entry)) = inbox.pending_guard_cancels.pop_front() else {
            break;
        };
        if ready_at.is_some_and(|at| at > now) {
            inbox.pending_guard_cancels.push_back((ready_at, entry));
            continue;
        }
        if let Some((defer_until, retry)) = fire_guard_cancel(
            entry,
            writer,
            creds,
            http_pool,
            governor,
            stop,
            run_id,
            lane,
            inbox,
            ledger,
        ) {
            inbox.pending_guard_cancels.push_back((defer_until, retry));
        }
    }
}

/// Emit a single cached guard cancel with zero fold read: builds the cancel strictly from the
/// cached [`OrderEndpointConfig`] and venue order ID, appends a durable zero-debit
/// `Record::OrderIntent` stamped at `reading.cut = max(enter_intent_seq, ack_seq) + 1` (clamped
/// to `inbox.last_reading_cut` for replay monotonicity), and dispatches straight onto
/// `Purpose::Cancel` (HTTP) or the live TWS session.
///
/// Returns `Some((ready_at, entry))` only when the cancel must wait briefly for a cancel socket,
/// HTTP slot, or rate-governor permit without touching the fold.
#[allow(clippy::too_many_arguments)]
fn fire_guard_cancel(
    entry: CachedLiveOrder,
    writer: &Arc<TapeWriter>,
    creds: &Credentials,
    http_pool: &mut OrderHttpPool,
    governor: &RateGovernor,
    stop: &StopSignal,
    run_id: u64,
    lane: &mut http::Lane,
    inbox: &mut OrderInbox,
    ledger: &Ledger,
) -> Option<(Option<Instant>, CachedLiveOrder)> {
    let (venue_order_id, ack_seq, tws_order_id) = match &entry.state {
        CachedOrderState::Ready {
            venue_order_id,
            ack_seq,
            tws_order_id,
        } => (venue_order_id.clone(), *ack_seq, *tws_order_id),
        CachedOrderState::PendingAck { .. } => return None,
    };
    let fallback_tpl;
    let template = match &entry.cancel_template {
        Some(tpl) => tpl,
        None => {
            let Ok(tpl) = CancelTemplate::compile(&entry.endpoint) else {
                return None;
            };
            fallback_tpl = tpl;
            &fallback_tpl
        }
    };
    let Ok(method) = template.render_into(
        &venue_order_id,
        entry.listing_code.as_deref(),
        &mut inbox.cancel_target_buf,
        &mut inbox.cancel_body_buf,
    ) else {
        return None;
    };
    let priority = Priority::CancelHedge;
    match governor.order_wait(&entry.origin, priority) {
        Ok(None) => {}
        Ok(Some(wait)) => return Some((Some(Instant::now() + wait), entry)),
        Err(_) => return None,
    }
    let http_connection = match entry.endpoint.transport {
        OrderTransport::Http1Tls => {
            if lane.full() {
                return Some((None, entry));
            }
            // classified(wire_fact): RFC 2818 default HTTPS port
            let (host, port) = split_host_port(&entry.host, 443);
            match http_pool.take(&entry.origin, host, port, Purpose::Cancel) {
                Ok(Some(conn)) => Some(conn),
                Ok(None) => return Some((None, entry)),
                Err(err) => {
                    eprintln!("capture: guard-cancel connect failed on {}: {err}", entry.origin);
                    return None;
                }
            }
        }
        OrderTransport::TwsProto => {
            let sess = inbox.broker.live.get(&entry.host)?;
            let oid = tws_order_id?;
            if sess.broken || sess.pending.contains_key(&(oid, true)) {
                return None;
            }
            None
        }
    };

    let cancel_client_id = format!("gc-{}-{}", entry.enter_intent_seq, entry.client_order_id);
    let now = clock::now();
    let deadline_dur = http::RESPONSE_LIMIT;
    let deadline_ns = u64::try_from(deadline_dur.as_nanos()).expect("response limit fits u64 ns");
    let deadline_mono = now.monotonic_ns.checked_add(deadline_ns)?;
    let deadline_instant = Instant::now() + deadline_dur;
    let reading_cut = entry
        .enter_intent_seq
        .max(ack_seq)
        .checked_add(1)?
        .max(inbox.last_reading_cut);
    inbox.last_reading_cut = inbox.last_reading_cut.max(reading_cut);

    let intent_meta = write_guard_cancel_wal_bytes(
        method,
        &inbox.cancel_target_buf,
        &inbox.cancel_body_buf,
        &entry.client_order_id,
        &venue_order_id,
        reading_cut,
        now.wall_ns,
        now.monotonic_ns,
        &entry.host,
        entry.broker_client,
    );
    let intent = Record::OrderIntent {
        client_order_id: cancel_client_id.clone(),
        origin: entry.origin.clone(),
        account: entry.account.clone(),
        asset: entry.asset.clone(),
        worst_debit: "0".to_owned(),
        worst_loss: "0".to_owned(),
        deadline_monotonic_ns: deadline_mono,
        payload: intent_meta,
    };
    let intent_seq = match writer.append_durable_with_deps(intent, &[]) {
        Ok(env) => env.seq.0,
        Err(err) => {
            eprintln!("capture: WAL guard-cancel OrderIntent F_FULLFSYNC failed: {err}");
            stop.trigger("wal_fsync_failed");
            return None;
        }
    };
    inbox.pending_intents.push(PendingIntent {
        seq: intent_seq,
        origin: entry.origin.clone(),
        account: entry.account.clone(),
        client_order_id: cancel_client_id.clone(),
        asset: Asset::of(Scoped::of(b"asset", entry.asset.as_bytes())),
        worst_debit: Q::zero(),
        listing_code: entry.listing_code.clone(),
        position: None,
        liquidity: None,
        released: true,
        acted: false,
    });

    let mut probe = WriteProbe::new(
        || clock::now().monotonic_ns,
        deadline_mono,
        deadline_instant,
    );
    let (status, accepted, detail, ack_frames) = match entry.endpoint.transport {
        OrderTransport::Http1Tls => {
            let Some(signer) = creds.get(&entry.origin) else {
                let _ = record_outcome(
                    writer,
                    stop,
                    &cancel_client_id,
                    &entry.origin,
                    &entry.account,
                    DispatchStatus::PreSendRefused,
                    "no_credentials_for_origin",
                    &mut inbox.pending_intents,
                );
                return None;
            };
            // classified(wire_fact): RFC 2818 default HTTPS port
            let (connect_host, connect_port) = split_host_port(&entry.host, 443);
            let Ok(mut headers) =
                signer.sign_request(method, connect_host, &inbox.cancel_target_buf)
            else {
                let _ = record_outcome(
                    writer,
                    stop,
                    &cancel_client_id,
                    &entry.origin,
                    &entry.account,
                    DispatchStatus::PreSendRefused,
                    "signing_failed",
                    &mut inbox.pending_intents,
                );
                return None;
            };
            headers.push(Header::plain("Content-Type", "application/json"));
            let (conn, handle_guard) = http_connection.expect("HTTP cancel socket prepared");
            let body_opt = if inbox.cancel_body_buf.is_empty() {
                None
            } else {
                Some(inbox.cancel_body_buf.as_slice())
            };
            let send = governor.write_order(&entry.origin, priority, deadline_instant, stop, || {
                conn.start_order(
                    method,
                    &inbox.cancel_target_buf,
                    &headers,
                    body_opt,
                    stop.flag(),
                    &mut probe,
                )
            });
            match send {
                Ok(Ok(socket)) => {
                    let dispatch = Dispatch {
                        pending: None,
                        client_order_id: cancel_client_id,
                        origin: entry.origin.clone(),
                        account: entry.account,
                        host: connect_host.into(),
                        port: connect_port,
                        quote_receipt: None,
                        ack_channel: entry.endpoint.ack_channel,
                        reply_order_id_path: entry.endpoint.reply_order_id_path.clone(),
                        cancel_native_id: Some(venue_order_id),
                        run_id,
                        intent_seq,
                        probe,
                        is_cancel: true,
                        cancel_target_client: Some(entry.client_order_id),
                    };
                    lane.enqueue(
                        dispatch,
                        http::Read {
                            seq: intent_seq,
                            origin: entry.origin,
                            socket,
                            guard: handle_guard,
                            until: Instant::now() + http::RESPONSE_LIMIT,
                        },
                        stop,
                    );
                    return None;
                }
                Ok(Err(err)) if probe.attempt().is_some() => uncertain(&err.to_string()),
                Ok(Err(err)) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    format!("pre_send_refused: {err}"),
                    Vec::new(),
                ),
                Err(reason) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    reason.into(),
                    Vec::new(),
                ),
            }
        }
        OrderTransport::TwsProto => {
            let sess = inbox.broker.live.get_mut(&entry.host)?;
            let oid = tws_order_id.expect("TWS order_id verified pre-WAL");
            let wire_payload =
                match (TwsRequest::CancelOrder { order_id: oid }).to_v228_payload() {
                Ok(b) => b,
                Err(err) => {
                    let _ = record_outcome(
                        writer,
                        stop,
                        &cancel_client_id,
                        &entry.origin,
                        &entry.account,
                        DispatchStatus::PreSendRefused,
                        &format!("tws_encode_failed: {err}"),
                        &mut inbox.pending_intents,
                    );
                    return None;
                }
            };
            match governor.write_order(&entry.origin, priority, deadline_instant, stop, || {
                sess.conn
                    .send_frame_tracked(&wire_payload, stop.flag(), &mut probe)
            }) {
                Ok(Ok(())) => {
                    let dispatch = Dispatch {
                        pending: None,
                        client_order_id: cancel_client_id,
                        origin: entry.origin,
                        account: entry.account,
                        host: entry.host,
                        port: 0,
                        quote_receipt: None,
                        ack_channel: entry.endpoint.ack_channel,
                        reply_order_id_path: entry.endpoint.reply_order_id_path.clone(),
                        cancel_native_id: Some(venue_order_id),
                        run_id,
                        intent_seq,
                        probe,
                        is_cancel: true,
                        cancel_target_client: Some(entry.client_order_id),
                    };
                    sess.pending.insert((oid, true), (deadline_instant, dispatch));
                    return None;
                }
                Ok(Err(err)) if probe.attempt().is_some() => {
                    sess.broken = true;
                    uncertain(&format!("tws_send: {err}"))
                }
                Ok(Err(err)) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    format!("tws_pre_send: {err}"),
                    Vec::new(),
                ),
                Err(reason) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    reason.into(),
                    Vec::new(),
                ),
            }
        }
    };
    let finished = Dispatch {
        pending: None,
        client_order_id: cancel_client_id,
        origin: entry.origin,
        account: entry.account,
        host: entry.host,
        port: 0,
        quote_receipt: None,
        ack_channel: entry.endpoint.ack_channel,
        reply_order_id_path: entry.endpoint.reply_order_id_path.clone(),
        cancel_native_id: Some(venue_order_id),
        run_id,
        intent_seq,
        probe,
        is_cancel: true,
        cancel_target_client: Some(entry.client_order_id),
    }
    .finish(
        (status, accepted, detail, ack_frames),
        None,
        writer,
        stop,
        ledger,
        &mut inbox.pending_intents,
    );
    inbox.on_dispatch_finished(finished, None, ledger.guards(), ledger.contingent());
    None
}

type DispatchResult = (DispatchStatus, bool, String, Vec<(u16, Vec<u8>)>);
fn uncertain(reason: &str) -> DispatchResult {
    (
        DispatchStatus::WireUncertain,
        true,
        format!("wire_uncertain: {reason}"),
        Vec::new(),
    )
}
/// This receipt is independent of the fold cut: the boundary itself made the
/// dispatch. Both live admission and the audit's physical scan see it first.
fn uncertain_dispatch(env: &tape::record::Envelope) -> Option<codec::DecodeError> {
    if let Record::OrderOutcome {
        origin, status: DispatchStatus::WireUncertain, detail, ..
    } = &env.record {
        Some(codec::DecodeError::new(origin, intake::transport::CHANNEL, detail))
    } else {
        None
    }
}

impl Dispatch {
    /// Use the run's bindings, not a second grammar for the live path. A wrapped
    /// entry has no venue frame reader: the same parser also checks it on replay.
    fn http_identity(&self, codecs: &codec::Codecs, body: &[u8]) -> Result<Option<String>, String> {
        if let Some(receipt) = &self.quote_receipt {
            // The cache bound the RFQ cancellation path before the WAL.
            // Custody independently reads this same reply as a ticket.
            return codec::order_wire::quote_id(receipt, body).map(Some).map_err(str::to_owned);
        }
        let channel = self.ack_channel.as_deref();
        if channel == Some(intake::entry::CHANNEL) {
            if self.is_cancel {
                // A cancellation is not an entry proof and can return an empty object.
                let value: Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
                if !value.is_object() || value.get("error").is_some_and(|e| !e.is_null()) {
                    return Err("invalid cancel acknowledgement".into());
                }
                return Ok(None);
            }
            return intake::entry::submitted_id(body).map(Some).map_err(str::to_owned);
        }
        if let Some(channel) = channel {
            let events = codecs.decode(&self.origin, channel, &self.account, 0, body)
                .map_err(|err| err.to_string())?;
            if self.is_cancel {
                let Some(target) = &self.cancel_native_id else {
                    return Err("cancel has no native target".into());
                };
                if !events.iter().any(|e| matches!(e, view::Event::AccountEvidence {
                    fact: view::AccountFact::OrderCancellation { order_id, .. }, ..
                } if order_id == target)) {
                    return Err("acknowledgement does not cancel the requested order".into());
                }
                return Ok(None);
            }
            let id = extract_reply_order_id(body, &self.reply_order_id_path)
                .ok_or("missing native submission id")?;
            if !events.iter().any(|e| matches!(e, view::Event::OrderState {
                order_id, client_order_id, ..
            } if *order_id == id && (client_order_id.is_empty() || *client_order_id == self.client_order_id))) {
                return Err("acknowledgement does not identify the submitted order".into());
            }
            return Ok(Some(id));
        }
        // The HTTP result envelope is the sole acknowledgement on endpoints
        // with no separate frame reader. A 2xx may still carry a failed result.
        let value: Value = serde_json::from_slice(body).map_err(|e| e.to_string())?;
        if self.is_cancel {
            let Some([result]) = value["results"].as_array().map(Vec::as_slice) else {
                return Err("missing individual cancellation result".into());
            };
            if result["success"].as_bool() != Some(true) || self.cancel_native_id.is_none()
                || result["order_id"].as_str() != self.cancel_native_id.as_deref() {
                return Err("cancellation not confirmed for requested order".into());
            }
            return Ok(None);
        }
        if value["success"].as_bool() != Some(true)
            || value["success_response"].get("client_order_id")
                .is_some_and(|v| v.as_str() != Some(self.client_order_id.as_str())) {
            return Err("entry not confirmed for submitted client".into());
        }
        let id = extract_reply_order_id(body, &self.reply_order_id_path)
            .ok_or("missing native submission id")?;
        Ok(Some(id))
    }
}

fn http_dispatch(
    resp: wire::http1::Response,
    dispatch: &Dispatch,
    codecs: &codec::Codecs,
) -> (DispatchResult, Option<String>) {
    match resp.status {
        200..=299 => {
            let checked = dispatch.http_identity(codecs, &resp.body);
            let frames = if checked.is_err() || dispatch.ack_channel.is_some() || dispatch.quote_receipt.is_some() {
                vec![(resp.status, resp.body)]
            } else {
                Vec::new()
            };
            match checked {
                Ok(id) => ((DispatchStatus::Accepted, true, format!("http {}", resp.status), frames), id),
                Err(why) => ((DispatchStatus::WireUncertain, true,
                    format!("wire_uncertain: http {}: {why}", resp.status), frames), None),
            }
        }
        // HTTP 409 Conflict can indicate a duplicate accepted order: treat
        // conservatively as WireUncertain so active reserves are NEVER released!
        408 | 409 | 429 | 500..=599 => (
            (
                DispatchStatus::WireUncertain,
                true,
                format!("http {} (uncertain)", resp.status),
                Vec::new(),
            ),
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
            ((DispatchStatus::VenueRejected, false, msg, Vec::new()), None)
        }
        other => (
            (
                DispatchStatus::WireUncertain,
                true,
                format!("http {other} unexpected"),
                Vec::new(),
            ),
            None,
        ),
    }
}
struct DispatchFinished {
    origin: String,
    account: String,
    client_order_id: String,
    is_cancel: bool,
    cancel_target_client: Option<String>,
    status: DispatchStatus,
    ack_seq: Option<u64>,
}
struct Dispatch {
    pending: Option<PendingSubmission>,
    client_order_id: String,
    origin: String,
    account: String,
    host: String,
    port: u16,
    quote_receipt: Option<String>,
    ack_channel: Option<String>,
    reply_order_id_path: Vec<String>,
    cancel_native_id: Option<String>,
    run_id: u64,
    intent_seq: u64,
    probe: WriteProbe,
    is_cancel: bool,
    cancel_target_client: Option<String>,
}
impl Dispatch {
    fn finish(
        self,
        result: DispatchResult,
        response_ns: Option<u64>,
        writer: &TapeWriter,
        stop: &StopSignal,
        ledger: &Ledger,
        pending_intents: &mut [PendingIntent],
    ) -> DispatchFinished {
        let (status, accepted, detail, ack_frames) = result;
        let Self {
            pending,
            client_order_id,
            origin,
            account,
            ack_channel,
            run_id,
            intent_seq,
            probe,
            is_cancel,
            cancel_target_client,
            ..
        } = self;
        let outcome = record_outcome(
            writer,
            stop,
            &client_order_id,
            &origin,
            &account,
            status,
            &detail,
            pending_intents,
        );
        // The outcome was written from the dispatch, not from the reply. It binds
        // uncertainty even if the venue response is inside a capture wrapper or absent.
        if let Some(env) = outcome {
            if let Some(why) = uncertain_dispatch(&env) {
                ledger.refuse(&env, &why);
            }
        }
        let mut ack_seq = None;
        // An untrusted reply must not enter the ordinary account reader as a
        // statement about some *other* order. Keep its bytes bound to this WAL;
        // intake::entry never admits a WireUncertain outcome as an entry proof.
        let response_channel = if self.quote_receipt.is_some()
            || status == DispatchStatus::WireUncertain && !ack_frames.is_empty()
        {
            Some(intake::entry::CHANNEL)
        } else {
            ack_channel.as_deref()
        };
        if let Some(ack_ch) = response_channel {
            for (frame_kind, ack_body) in ack_frames {
                let frame = if ack_ch == intake::entry::CHANNEL {
                    let reply = intake::entry::Reply {
                        origin: origin.clone(),
                        run_id,
                        intent_seq,
                        client: client_order_id.clone(),
                        body: ack_body,
                    };
                    match reply.frame(&account, frame_kind) {
                        Ok(frame) => frame,
                        Err(_) => {
                            stop.trigger("invalid_entry_receipt");
                            return DispatchFinished {
                                origin,
                                account,
                                client_order_id,
                                is_cancel,
                                cancel_target_client,
                                status,
                                ack_seq,
                            };
                        }
                    }
                } else {
                    Record::Frame {
                        stream_id: 0,
                        origin: origin.clone(),
                        channel: ack_ch.to_owned(),
                        account: account.clone(),
                        direction: Direction::In,
                        kind: frame_kind,
                        payload: ack_body,
                    }
                };
                match writer.append_durable(frame) {
                    Ok(env) => ack_seq = Some(env.seq.0),
                    Err(err) => {
                        eprintln!("capture: record order response: {err}");
                        stop.trigger("order_boundary_record_failed");
                    }
                }
            }
        }
        if let Some(attempt) = probe.attempt() {
            use intake::transport::{Receipt, WriteOutcome};
            let receipt = Receipt {
                schema: 1,
                intent_seq,
                run_id,
                origin: origin.clone(),
                account: account.clone(),
                client_order_id: client_order_id.clone(),
                transmission: probe.transmission().map(|tx| intake::transport::Transmission {
                    connection: tx.connection, first: tx.first, last: tx.last,
                    software_wall_ns: tx.software_wall_ns, hardware_raw_ns: tx.hardware_raw_ns,
                }),
                write_start_monotonic_ns: attempt.start_ns,
                write_end_monotonic_ns: attempt.end_ns,
                write_outcome: if attempt.flushed {
                    WriteOutcome::Flushed
                } else {
                    WriteOutcome::Error
                },
                response_monotonic_ns: response_ns,
            };
            if let Err(err) = receipt
                .into_frame()
                .and_then(|r| writer.append_durable(r).map_err(|e| e.to_string()))
            {
                eprintln!("capture: order transport receipt: {err}");
                stop.trigger("order_boundary_record_failed");
            }
        }
        if let Some(pending) = pending {
            let _ = pending.reply(accepted, &detail);
        }
        DispatchFinished {
            origin,
            account,
            client_order_id,
            is_cancel,
            cancel_target_client,
            status,
            ack_seq,
        }
    }
}

#[cfg(test)]
mod tests {
    /// An order enters a listing only where its venue did not last call it halted, closed or
    /// finalized; that record, by its cut, is the refusal's witness. A later resumption reopens
    /// it, and what another origin says of the listing decides nothing here.
    #[test]
    fn a_listing_its_venue_last_called_halted_closed_or_finalized_takes_no_new_order() {
        let listing = exact::name::Agreement::of(Scoped::of(b"kalshi market", b"KXLIFE"));
        let mut view = view::Folded::default();
        let say = |view: &mut view::Folded, seq: u64, origin: &str, kind: view::LifecycleKind| {
            view.apply(
                seq,
                view::Stamp {
                    wall_ns: seq,
                    monotonic_ns: seq,
                },
                &view::Event::LifecycleSignal {
                    origin: origin.to_owned(),
                    target: listing.clone(),
                    kind,
                    detail: String::new(),
                    effective_at: None,
                },
            );
        };
        assert_eq!(listing_trades(&view, "kalshi", &listing), Ok(()));
        say(&mut view, 1, "kalshi", view::LifecycleKind::Activated);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Ok(()));
        say(&mut view, 2, "kalshi", view::LifecycleKind::Halted);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Err("listing_halted at 2".to_owned()));
        say(&mut view, 3, "polymarket-us", view::LifecycleKind::Resumed);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Err("listing_halted at 2".to_owned()));
        say(&mut view, 4, "kalshi", view::LifecycleKind::Resumed);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Ok(()));
        say(&mut view, 5, "kalshi", view::LifecycleKind::Closed);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Err("listing_closed at 5".to_owned()));
        say(&mut view, 6, "kalshi", view::LifecycleKind::Finalized);
        assert_eq!(listing_trades(&view, "kalshi", &listing), Err("listing_finalized at 6".to_owned()));

        let mut determined = view::Folded::default();
        let stamp = view::Stamp { wall_ns: 7, monotonic_ns: 7 };
        determined.apply(7, stamp, &view::Event::Determination {
            listing: listing.clone(),
            value: Q::one(),
            unit: codec::num::usd_unit(),
            basis: None,
            label: "yes".into(),
            preliminary: true,
            stated_underlying: None,
        });
        assert_eq!(listing_trades(&determined, "kalshi", &listing), Err("listing_determined".into()));
        determined.apply(8, stamp, &view::Event::SettlementFinalized { listing: listing.clone() });
        assert_eq!(listing_trades(&determined, "kalshi", &listing), Err("listing_determined".into()));
    }

    use super::*;
    use codec::order_wire::encode_rfq_quote;
    use exact::name::{Agreement, Scoped, Source};
    use exact::schema::{Param, ParamValue, Side};
    use view::{Event, RfqAction, RfqDetails, RfqLegSelection, Stamp};

    /// A word whose acting origin is fed from a host the venue's term calls demo is refused,
    /// with the origin, the host and the term; the same word on the production host is taken;
    /// and an acting origin with no feed in the run is asked nothing.
    #[test]
    fn a_word_is_taken_only_where_each_acting_feed_reads_a_production_host() {
        let word = WordSpec {
            said: "trade".to_owned(),
            at: "2026-12-13".to_owned(),
            given_in: "test".to_owned(),
            acting: vec!["kalshi".to_owned(), "ibkr".to_owned()],
            tape: None,
        };
        let law = view::CapitalEnvironmentSpec {
            account_routes: Vec::new(),
            statement_entity: None,
            hosts: [("api.venue.example", "production"), ("demo.venue.example", "demo")]
                .into_iter()
                .map(|(host, environment)| (host.to_owned(), environment.to_owned()))
                .collect(),
            domain: "venue".to_owned(),
        };
        let laws: BTreeMap<_, _> =
            [("kalshi".to_owned(), vec![("kalshi.capital_environment".to_owned(), law.clone())])]
                .into_iter()
                .collect();
        let fed = |host: &str| -> BTreeMap<String, String> {
            [("kalshi".to_owned(), host.to_owned())].into_iter().collect()
        };
        assert_eq!(check_acting_feeds(&word, &fed("api.venue.example"), &laws), Ok(()));
        assert_eq!(check_acting_feeds(&word, &BTreeMap::new(), &laws), Ok(()));
        assert_eq!(
            check_acting_feeds(&word, &fed("demo.venue.example"), &laws),
            Err("the word acts on kalshi, whose feed reads demo.venue.example: \
                 kalshi.capital_environment names that host as demo, not production"
                .to_owned())
        );
        assert_eq!(
            check_acting_feeds(&word, &fed("other.example"), &laws),
            Err("the word acts on kalshi, whose feed reads other.example: \
                 kalshi.capital_environment does not name that host"
                .to_owned())
        );
        // Two terms for one origin are no one law, and neither is none.
        let twice: BTreeMap<_, _> = [(
            "kalshi".to_owned(),
            vec![("a".to_owned(), law.clone()), ("b".to_owned(), law)],
        )]
        .into_iter()
        .collect();
        for laws in [twice, BTreeMap::new()] {
            assert_eq!(
                check_acting_feeds(&word, &fed("api.venue.example"), &laws),
                Err("the word acts on kalshi, whose feed reads api.venue.example, and no one \
                     capital-environment term is declared for it"
                    .to_owned())
            );
        }
    }

    #[test]
    fn tws_transport_matches_only_decisive_order_frames() {
        use std::io::{Read, Write};
        use std::net::{TcpListener, TcpStream};
        fn read(stream: &mut TcpStream) -> Vec<u8> {
            let mut size = [0; 4];
            stream.read_exact(&mut size).expect("frame size");
            let mut bytes = vec![0; usize::try_from(u32::from_be_bytes(size)).expect("length")];
            stream.read_exact(&mut bytes).expect("frame");
            bytes
        }
        fn send(stream: &mut TcpStream, bytes: &[u8]) {
            stream
                .write_all(&u32::try_from(bytes.len()).expect("length").to_be_bytes())
                .expect("length");
            stream.write_all(bytes).expect("payload");
        }
        // Exact OrderStatus(101, Submitted), checked against the archived v228 frame.
        let submitted = b"\x00\x00\x00\xcb\x08\x65\x12\x09Submitted\x1a\x01\x30\x22\x01\x35\x29\x00\x00\x00\x00\x00\x00\x00\x00\x30\x85\xf8\x36";
        let fixture: Value = serde_json::from_slice(include_bytes!(
            "../../../rows/evidence/fixtures/ibkr/account/tws_v228_order_status.json"
        ))
        .expect("fixture");
        assert_eq!(
            fixture["payload_sha256"],
            String::from_utf8(view::source::sha256_digest(submitted).lower_hex()).expect("hex")
        );
        let listener = TcpListener::bind("127.0.0.1:0").expect("listen");
        let addr = listener.local_addr().expect("address").to_string();
        let cancel = TwsRequest::CancelOrder { order_id: 101 }
            .to_v228_payload()
            .expect("cancel");
        let expected = cancel.clone();
        let (tx, rx) = std::sync::mpsc::channel();
        let peer = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("peer");
            stream
                .set_read_timeout(Some(Duration::from_secs(3)))
                .expect("timeout");
            let mut hello = [0; 4];
            stream.read_exact(&mut hello).expect("hello");
            assert_eq!(&hello, b"API\0");
            assert_eq!(read(&mut stream), b"v228..228 +PACEAPI");
            send(&mut stream, b"228\x0020261206 22:22:33 EST\x00");
            let _start = read(&mut stream);
            assert_eq!(read(&mut stream), expected);
            send(&mut stream, submitted); // right ID, not a cancellation
            send(&mut stream, b"\x00\x00\x00\xcb\x08\x66\x12\x09Cancelled"); // wrong ID
            let t = clock::now().monotonic_ns;
            send(&mut stream, b"\x00\x00\x00\xcb\x08\x65\x12\x09Cancelled");
            assert_eq!(read(&mut stream), expected);
            send(&mut stream, submitted);
            rx.recv_timeout(Duration::from_secs(3))
                .expect("test completed");
            t
        });
        let stop = StopSignal::new();
        let mut conn = TwsConnection::connect(
            &addr,
            "v228..228 +PACEAPI",
            228,
            42,
            Duration::from_secs(2),
            Some(Duration::from_millis(25)),
        )
        .expect("connect");
        let deadline = Instant::now() + Duration::from_secs(2);
        let mut expired = WriteProbe::new(|| clock::now().monotonic_ns, 0, deadline);
        assert!(conn
            .send_frame_tracked(&cancel, stop.flag(), &mut expired)
            .is_err());
        assert!(expired.attempt().is_none());
        let mut probe = WriteProbe::new(|| clock::now().monotonic_ns, u64::MAX, deadline);
        conn.send_frame_tracked(&cancel, stop.flag(), &mut probe)
            .expect("write");
        conn.nonblocking().expect("nonblocking");
        let (poll, _wake) = WakeablePoll::new().unwrap();
        let mut read_match = || loop {
            match conn.read_frame(stop.flag()) {
                Ok(raw) => {
                    let at = clock::now().monotonic_ns;
                    return (
                        broker::response(codec::ibkr::decode_v228(&raw).unwrap())
                            .unwrap()
                            .0,
                        at,
                    );
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    assert!(Instant::now() < deadline);
                    poll.wait(
                        &conn,
                        deadline
                            .checked_duration_since(Instant::now())
                            .or(Some(Duration::ZERO)),
                    )
                    .unwrap();
                }
                Err(e) => panic!("{e}"),
            }
        };
        assert_eq!(read_match().0, (101, false));
        assert_eq!(read_match().0, (102, true));
        let (key, response) = read_match();
        assert_eq!(key, (101, true));
        let attempt = probe.attempt().unwrap();
        assert!(
            attempt.flushed && attempt.start_ns <= attempt.end_ns && attempt.end_ns <= response
        );
        conn.send_frame(&cancel).expect("second request");
        // An unmatched order cannot hold the caller in a receive loop.
        let mut seen = false;
        loop {
            match conn.read_frame(stop.flag()) {
                Ok(raw) => {
                    assert_eq!(
                        broker::response(codec::ibkr::decode_v228(&raw).unwrap())
                            .unwrap()
                            .0,
                        (101, false)
                    );
                    seen = true;
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    if seen {
                        break;
                    }
                    assert!(Instant::now() < deadline);
                    poll.wait(
                        &conn,
                        deadline
                            .checked_duration_since(Instant::now())
                            .or(Some(Duration::ZERO)),
                    )
                    .unwrap();
                }
                Err(e) => panic!("{e}"),
            }
        }
        tx.send(()).expect("release peer");
        assert!(peer.join().expect("join") <= response);
    }

    fn parse_q(s: &str) -> Q {
        read_decimal(s.as_bytes(), Exponents::None).expect("valid Q")
    }

    #[test]
    fn kalshi_rfq_quote_bounds_handle_target_cost_leverage_and_non_integer_lots() {
        let st = Stamp {
            wall_ns: 1_797_060_000_000_000_000,
            monotonic_ns: 1,
        };
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let sources_dir = manifest_dir.join("../../rows/sources");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-TC-1"));
        let source = Source::of(Scoped::of(b"kalshi", b"KXMVECROSS-TC-1"));
        let declaration = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: source,
            params: vec![
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"base_max_size")),
                    value: ParamValue::Scalar { value: Q::from_u64(100) },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"price_tick")),
                    value: ParamValue::Scalar {
                        value: parse_q("0.01"),
                    },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"least_fill")),
                    value: ParamValue::Scalar { value: Q::one() },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"fee_type")),
                    value: ParamValue::Quantity {
                        quantity: exact::name::Quantity::of(Scoped::of(
                            b"fee_type",
                            b"quadratic",
                        )),
                    },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"full_payout")),
                    value: ParamValue::Scalar { value: Q::one() },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"fee_multiplier")),
                    value: ParamValue::Scalar { value: Q::one() },
                },
                Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", b"quote_currency")),
                    value: ParamValue::Asset {
                        asset: exact::name::Asset::of(Scoped::of(b"asset", b"USD")),
                    },
                },
            ],
            legs: Vec::new(),
        };
        let solicitation = Event::RfqSignal {
            origin: "kalshi".to_owned(),
            listing: listing.clone(),
            rfq_id: "rfq-tc-bound".to_owned(),
            action: RfqAction::Created,
            side: None,
            qty: None,
            price: None,
            details: Some(Box::new(RfqDetails {
                allowed_leg_misses: Some(1),
                legs: vec![RfqLegSelection {
                    event_id: Some("EV-1".to_owned()),
                    market_id: "MK-1".to_owned(),
                    listing: Some(Agreement::of(Scoped::of(b"kalshi market", b"MK-1"))),
                    side: Some(Side::Buy),
                    yes_settlement_value: None,
                }],
                target_cost: Some(parse_q("10")),
                ..RfqDetails::default()
            })),
        };
        let fixture = |mandatory: bool, flags: &[&[u8]]| {
            let mut folded = view::Folded::default();
            for mut ev in codec::terms::load_venue_terms_dir(&sources_dir).expect("load rows/sources") {
                if let Event::VenueTermDeclared(term) = &mut ev {
                    if let view::VenueTermRule::OrderEndpoints(cfg) = &mut term.rule {
                        for form in cfg.endpoints.iter_mut().filter_map(|rule| rule.quote.as_mut()) {
                            form.requires_post_only = mandatory;
                        }
                    }
                }
                folded.apply(1, st, &ev);
            }
            let mut event = declaration.clone();
            if let Event::ListingDeclared { params, .. } = &mut event {
                params.extend(flags.iter().map(|name| Param {
                    quantity: exact::name::Quantity::of(Scoped::of(b"term", name)),
                    value: ParamValue::Flag { value: true },
                }));
            }
            folded.apply(2, st, &event);
            folded.apply(3, st, &solicitation);
            folded
        };
        let mut view = fixture(false, &[]);
        let at = utc_from_wall_ns(st.wall_ns);

        // 1. Exact integer target-cost leverage: $10 @ no_bid=$0.90 => 100 contracts => $90+ outlay.
        let (method, path, body_90) = encode_rfq_quote(
            view.view.order_endpoint_config("kalshi", &at).expect("declared quote endpoint"),
            "rfq-tc-bound",
            (&parse_q("0.08"), &parse_q("0.90")),
            false,
            false,
            Some(0),
            Some(1),
        )
        .expect("encode 90c quote");
        let (debit_90, loss_90) = recompute_wire_order_bounds_at(
            Some(&view),
            "kalshi",
            "primary",
            &method,
            &path,
            Some(&body_90),
            &at,
        )
        .expect("90c target-cost quote must bound cleanly");
        assert!(
            matches!(debit_90.compare(&parse_q("90")), Cmp::Greater),
            "100 contracts @ $0.90 + fee must strictly exceed $90"
        );
        assert!(debit_90 == loss_90);
        // Only the NO branch exceeds the 100-contract limit at 91 cents.
        let (_, _, too_large) = encode_rfq_quote(
            view.view.order_endpoint_config("kalshi", &at).expect("quote endpoint"),
            "rfq-tc-bound", (&parse_q("0.08"), &parse_q("0.91")),
            false, false, Some(0), Some(1),
        ).expect("quote bytes");
        assert!(matches!(
            recompute_wire_order_bounds_at(
                Some(&view), "kalshi", "primary", &method, &path, Some(&too_large), &at,
            ),
            Err("outside_order_size")
        ));
        // A post-only quote is restricted to the zero maker schedule on
        // this quadratic series. Omitting the restriction permits taking.
        let mut passive = body_90.clone();
        passive["post_only"] = json!(true);
        let (maker_debit, maker_loss) = recompute_wire_order_bounds_at(
            Some(&view), "kalshi", "primary", &method, &path, Some(&passive), &at,
        ).expect("post-only schedule");
        assert!(maker_debit == parse_q("90") && maker_loss == maker_debit);

        let request = OrderRequest {
            client_order_id: "desk-quote".into(),
            origin: "kalshi".into(),
            account: Some("primary".into()),
            act: Act::RfqQuote {
                rfq_id: "rfq-tc-bound".into(),
                rfq_cut: 3,
                observed: st,
                listing,
                yes_bid: parse_q("0.08"),
                no_bid: parse_q("0.90"),
                rest_remainder: false,
            },
            deadline_monotonic_ns: 10,
            decision: None,
            guards: Vec::new(),
            contingent: None,
            semantic: None,
        };
        let local = Local {
            wall_ns: st.wall_ns,
            monotonic_ns: st.monotonic_ns,
            host: None,
            credential_account: "primary".into(),
            credentialed: true,
            sessions: Default::default(),
        };
        let written = wire_request(&view, &request, &local)
            .expect("typed quote to native wire");
        for constrained in [fixture(true, &[]), fixture(false, &[b"post_only"])] {
            let quote = wire_request(&constrained, &request, &local).expect("mandatory post-only");
            assert_eq!(quote["body"], passive);
            assert!(parse_q(quote["worst_debit"].as_str().unwrap()) == maker_debit);
            assert!(recompute_wire_order_bounds_at(
                Some(&constrained), "kalshi", "primary", &method, &path, Some(&body_90), &at,
            ).is_err());
        }
        assert!(wire_request(&fixture(true, &[b"auction_mode"]), &request, &local).is_err());
        assert_eq!(written["target"], path);
        let body = &written["body"];
        assert_eq!(body["allowed_leg_misses"], 1);
        assert_eq!(body["subaccount"], 0);
        assert!(parse_q(written["worst_debit"].as_str().expect("debit")) == debit_90);
        assert!(matches!(
            recompute_wire_order_bounds_at(
                Some(&view), "kalshi", "primary:sub:1", &method, &path, Some(body), &at,
            ),
            Err("quote_account_mismatch")
        ));
        use intake::liquidity::admit_wire_liquidity_with_overlay;
        let quote = admit_wire_liquidity_with_overlay(&view, "kalshi", body, &at, &[])
            .expect("one open invitation without a public book");
        assert_eq!(quote.reservation.solicitation.as_deref(), Some("rfq-tc-bound"));
        assert!(quote.reservation.uses.is_empty());
        assert_eq!(quote.evidence_seqs, vec![tape::record::Seq(3)]);
        let mut invitations = prepare::Invitations::default();
        assert_eq!(invitations.claim(&view.view, 0, &request), Ok(()));
        assert_eq!(invitations.claim(&view.view, 1, &request), Ok(()));
        assert_eq!(invitations.claim(&view.view, 0, &request), Err("rfq_already_committed"));
        let key = ("kalshi".into(), "primary".into(), request.client_order_id.clone());
        let overlay = [(key.clone(), &quote.reservation)];
        assert!(matches!(
            admit_wire_liquidity_with_overlay(&view, "kalshi", body, &at, &overlay),
            Err(reason) if reason == "rfq_already_committed"
        ));
        // A direct quote still owns the invitation after its own WAL
        // folds. Feed withdrawal invalidates it even after that transfer.
        let now = tape::clock::now();
        let mut live = request.clone();
        live.deadline_monotonic_ns = now.monotonic_ns + 60_000_000_000;
        let mut feed = fixture(false, &[]);
        let direct = prepare::Direct::bind(&feed.view, &live, "primary", now.wall_ns, None)
            .expect("direct quote");
        direct.check().expect("valid through commit");
        feed.view.record_liquidity_reservation(key.clone(), quote.reservation.clone()).unwrap();
        direct.check_dispatch().expect("own reservation retained the feed witness");
        let mut withdrawn = solicitation.clone();
        let Event::RfqSignal { action, .. } = &mut withdrawn else { unreachable!() };
        *action = RfqAction::Deleted;
        feed.apply(4, st, &withdrawn);
        assert_eq!(direct.check(), Err("custody_evidence_changed"));
        assert_eq!(direct.check_dispatch(), Err("custody_evidence_changed"));
        assert!(prepare::Direct::bind(&feed.view, &live, "primary", now.wall_ns, None).is_err());
        view.view.record_liquidity_reservation(key, quote.reservation).expect("durable quote");
        assert_eq!(invitations.claim(&view.view, 2, &request), Err("rfq_already_committed"));
        assert!(matches!(
            admit_wire_liquidity_with_overlay(&view, "kalshi", body, &at, &[]),
            Err(reason) if reason == "rfq_already_committed"
        ));

        // 2. Non-integer quotient: $10 / (1 - $0.55) = 22.222... => ceil_grid(1) = 23 contracts
        //    => >= 23 * $0.55 = $12.65 + fee, accepted cleanly by `#![no_std]` binary_order_debit!
        let (method2, path2, body_55) = encode_rfq_quote(
            view.view.order_endpoint_config("kalshi", &at).expect("declared quote endpoint"),
            "rfq-tc-bound",
            (&parse_q("0.40"), &parse_q("0.55")),
            false,
            false,
            None,
            Some(1),
        )
        .expect("encode 55c quote");
        let (debit_55, _) = recompute_wire_order_bounds_at(
            Some(&view),
            "kalshi",
            "primary",
            &method2,
            &path2,
            Some(&body_55),
            &at,
        )
        .expect("non-integer target-cost quotient must round up to lot grid and bound cleanly");
        assert!(
            matches!(debit_55.compare(&parse_q("12.65")), Cmp::Greater),
            "23 contracts @ $0.55 + fee must strictly exceed $12.65"
        );

        // 3. Non-deprecated RFQ quote cancel path is allowlisted with (0, 0) debit/loss.
        let template = CancelTemplate::quote(
            view.view.order_endpoint_config("kalshi", &at).unwrap(), "rfq-tc-bound",
        ).unwrap();
        let mut cp = String::new();
        let cm = template.render_into("quote-42", None, &mut cp, &mut Vec::new()).unwrap();
        let (cd, cl) =
            recompute_wire_order_bounds_at(Some(&view), "kalshi", "primary", cm, &cp, None, &at)
                .expect("RFQ quote cancel must be allowlisted");
        assert!(cd.is_zero() && cl.is_zero());

        // 4. Confirm endpoint without order body fails closed until confirm-to-quote reserve binding lands.
        assert!(matches!(
            recompute_wire_order_bounds_at(
                Some(&view),
                "kalshi",
                "primary",
                "PUT",
                "/trade-api/v2/communications/rfqs/rfq-tc-bound/quotes/quote-42/confirm",
                None,
                &at,
            ),
            Err("missing_order_body")
        ));
    }

    #[test]
    fn verify_cancel_targets_admits_zero_debit_post_fill_guard_cancel_and_rejects_forgeries() {
        use exact::name::{Agreement, Asset, Scoped};
        use exact::schema::Side;
        use view::{DispatchOutcome, Event, OrderIntent, Stamp};

        let mut folded = view::Folded::default();
        let st = Stamp {
            wall_ns: 1_765_432_800_000_000_000,
            monotonic_ns: 10_000,
        };
        let usd = Asset::of(Scoped::of(b"asset", b"USD"));
        let eur = Asset::of(Scoped::of(b"asset", b"EUR"));
        let listing = Agreement::of(Scoped::of(b"polymarket_us market", b"PM-RACE-1"));

        folded.apply(
            1,
            st,
            &Event::BalanceAttested {
                origin: "polymarket_us".to_owned(),
                account: "primary".to_owned(),
                asset: usd.clone(),
                total_cash: Some(parse_q("100")),
                available: Some(parse_q("100")),
                hold: Some(Q::zero()),
                net_liquidation: Some(parse_q("100")),
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        // Submit resting order `cid-filled` (reproducing live guard-cancel race `intent=67064290`
        // where WS `ORDER_STATE_FILLED` beats HTTP `order/entry-receipt`).
        folded.apply(
            2,
            st,
            &Event::OrderSubmitted {
                client_order_id: "cid-filled".to_owned(),
                origin: "polymarket_us".to_owned(),
                account: "primary".to_owned(),
                asset: usd.clone(),
                worst_debit: parse_q("10"),
                worst_loss: parse_q("10"),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(listing.clone()),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        folded.apply(
            3,
            st,
            &Event::OrderState {
                origin: "polymarket_us".to_owned(),
                account: "primary".to_owned(),
                asset: usd.clone(),
                listing: listing.clone(),
                order_id: "ex-filled-1".to_owned(),
                client_order_id: "cid-filled".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: parse_q("0.50"),
                qty: parse_q("20"),
                filled: Some(parse_q("20")),
                terminal: true,
                status: "ORDER_STATE_FILLED".to_owned(),
            },
        );
        let filled_key = (
            "polymarket_us".to_owned(),
            "primary".to_owned(),
            "cid-filled".to_owned(),
        );
        assert!(
            folded.view.open_reserves()[&filled_key]
                .terminal_filled_cut
                .is_some(),
            "terminal WS fill stamps terminal_filled_cut before balance release"
        );

        // Positive 1: Zero-debit guard cancel targeting `ex-filled-1` (already terminally filled
        // on WS while still in `open_reserves`) MUST be admitted with zero relief
        // (`post == existing_enc <= cash`) and strict `Asset` binding.
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &usd,
                &["ex-filled-1"],
                Some("cid-filled"),
                None,
            ),
            Ok(())
        );
        // Adversarial 1: Unknown / forged target ID MUST fail closed.
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &usd,
                &["ex-forged"],
                Some("cid-filled"),
                None,
            ),
            Err("cancel_post_encumbrance_unproven")
        );
        // Adversarial 2: Wrong asset on a tracked filled reserve MUST fail closed.
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &eur,
                &["ex-filled-1"],
                Some("cid-filled"),
                None,
            ),
            Err("cancel_post_encumbrance_unproven")
        );
        // Adversarial 3: Mismatched `cancel_client_order_id` MUST fail closed.
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &usd,
                &["ex-filled-1"],
                Some("cid-other"),
                None,
            ),
            Err("cancel_target_mismatch")
        );
        // Adversarial 4: Duplicate target via both client ID and venue alias MUST fail closed.
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &usd,
                &["cid-filled", "ex-filled-1"],
                Some("cid-filled"),
                None,
            ),
            Err("duplicate_cancel_target")
        );
        // Adversarial 5: Declared post-cancel encumbrance exceeding pool cash MUST fail closed.
        let over_cash = parse_q("150");
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &usd,
                &["ex-filled-1"],
                Some("cid-filled"),
                Some(&over_cash),
            ),
            Err("cancel_relief_refused")
        );
        // Adversarial 6: Order already closed & removed from `open_reserves` (`VenueRejected`)
        // cannot bypass asset binding via un-typed closed IDs.
        folded.apply(
            4,
            st,
            &Event::OrderSubmitted {
                client_order_id: "cid-closed".to_owned(),
                origin: "polymarket_us".to_owned(),
                account: "primary".to_owned(),
                asset: usd.clone(),
                worst_debit: parse_q("5"),
                worst_loss: parse_q("5"),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(listing),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        folded.apply(
            5,
            st,
            &Event::OrderDispatched {
                client_order_id: "cid-closed".to_owned(),
                origin: "polymarket_us".to_owned(),
                account: "primary".to_owned(),
                outcome: DispatchOutcome::VenueRejected,
            },
        );
        assert_eq!(
            verify_cancel_targets(
                &folded.view,
                "polymarket_us",
                "primary",
                &eur,
                &["cid-closed"],
                Some("cid-closed"),
                None,
            ),
            Err("cancel_post_encumbrance_unproven")
        );
    }
}
