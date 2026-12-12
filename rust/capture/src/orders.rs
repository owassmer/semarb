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

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io;
use std::os::fd::AsFd;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use codec::ibkr::{place_order_from_wire_json, Request as TwsRequest, TwsMessage};
use codec::order_wire::{decode_order_wire, OrderQtyWire};
use exact::certificate::Verdict;
use exact::decimal::{read as read_decimal, Exponents};
use exact::funding::{
    binary_order_debit, linear_order_bounds, quote_buy_order_bounds, Funded, LossRoom, OrderSpec,
};
use exact::instant::UtcInstant;
use exact::name::{Asset, Scoped};
use exact::num::{Cmp, Sign, Q};
use exact::opt::Opt;
use exact::schema::Side;
use intake::Fold;
use serde_json::{json, Value};
use tape::clock;
use tape::record::{Direction, DispatchStatus, Record, Seq};
use tape::store::{TapeReader, TapeWriter};
use tape::submission::{Incoming, PendingSubmission, Progress, Submissions};
use view::terms::{endpoint_rule_matches, utc_from_wall_ns};
use view::{EndpointDecision, OrderEndpointConfig, OrderTransport, View};
use wire::credentials::Credentials;
use wire::http1::HttpConnection;
use wire::poll::WakeablePoll;
use wire::sign::Header;
use wire::tls::{ShutdownHandle, TrustStore};
use wire::tws::TwsConnection;
use wire::write::WriteProbe;

use crate::governor::{Priority, RateGovernor};
use crate::{HandleGuard, StopSignal, TwsConfig};

const ORDER_HTTP_IDLE_MAX: Duration = Duration::from_secs(45);

/// Persistent pre-warmed HTTP/1.1 TLS connection pool exclusively for hot-path order submission
/// and cancellation (`B3` / `C3`), eliminating cold TCP+TLS handshakes per order while strictly
/// preventing double-sends on stale sockets.
struct OrderHttpPool {
    conns: BTreeMap<(String, u16), (HttpConnection, HandleGuard, Instant)>,
}

impl OrderHttpPool {
    fn new() -> Self {
        Self {
            conns: BTreeMap::new(),
        }
    }

    /// Best-effort pre-warming of persistent TLS order connections for acting HTTP origins at
    /// boundary startup so even the first order or cancel pays zero handshake latency.
    fn prewarm(
        &mut self,
        view: &View,
        host_overrides: &BTreeMap<String, String>,
        trust: &TrustStore,
        stop: &StopSignal,
    ) {
        let Some(word) = view.word() else {
            return;
        };
        let now_utc = utc_from_wall_ns(clock::now().wall_ns);
        for origin in &word.acting {
            if stop.is_stopped() {
                return;
            }
            let Some(ep_cfg) = view.order_endpoint_config(origin, &now_utc) else {
                continue;
            };
            if !matches!(ep_cfg.transport, OrderTransport::Http1Tls) {
                continue;
            }
            let resolved = match host_overrides.get(origin) {
                Some(h) if !h.is_empty() => h.as_str(),
                _ => ep_cfg.default_host.as_str(),
            };
            if resolved.is_empty() {
                continue;
            }
            let (host, port) = split_host_port(resolved, 443);
            let key = (host.to_owned(), port);
            if self.conns.contains_key(&key) {
                continue;
            }
            let mut guard = None;
            if let Ok(conn) = HttpConnection::connect_interruptible(
                host,
                port,
                trust,
                Duration::from_secs(3),
                Some(Duration::from_secs(10)),
                stop.flag(),
                |sock| {
                    guard = Some(stop.register(ShutdownHandle::of(sock)?));
                    Ok(())
                },
            ) {
                if let Some(g) = guard {
                    self.conns.insert(key, (conn, g, Instant::now()));
                }
            }
        }
    }

    /// Acquire a live, verified-idle keep-alive connection for `(host, port)`, or establish a
    /// fresh TLS connection before a single byte of the order is written.
    fn take_or_connect(
        &mut self,
        host: &str,
        port: u16,
        trust: &TrustStore,
        connect_timeout: Duration,
        stop: &StopSignal,
    ) -> io::Result<(HttpConnection, HandleGuard)> {
        let key = (host.to_owned(), port);
        if let Some((mut conn, guard, last_used)) = self.conns.remove(&key) {
            if last_used.elapsed() < ORDER_HTTP_IDLE_MAX && conn.check_idle_alive() {
                return Ok((conn, guard));
            }
            drop(guard);
            drop(conn);
        }
        let mut handle_guard = None;
        let conn = HttpConnection::connect_interruptible(
            host,
            port,
            trust,
            connect_timeout,
            Some(Duration::from_secs(10)),
            stop.flag(),
            |sock| {
                handle_guard = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        )?;
        let guard = handle_guard.ok_or_else(|| {
            io::Error::other("missing shutdown handle registration on order HTTP connect")
        })?;
        Ok((conn, guard))
    }

    /// Return a cleanly completed reusable HTTP/1.1 connection to the pool for zero-RTT reuse.
    fn put_back(&mut self, host: &str, port: u16, conn: HttpConnection, guard: HandleGuard) {
        if conn.is_reusable() {
            self.conns
                .insert((host.to_owned(), port), (conn, guard, Instant::now()));
        } else {
            drop(guard);
            drop(conn);
        }
    }
}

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
    let said = val["said"].as_str().ok_or("word missing said")?.to_owned();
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
    if !terms.admits_sell && matches!(wire.side, Side::Sell) {
        return Err("sell_prohibited_by_contract_terms");
    }

    match wire.qty {
        OrderQtyWire::QuoteBuy { quote_size } => {
            if !matches!(wire.side, Side::Buy) {
                return Err("invalid_order_body_bounds");
            }
            match quote_buy_order_bounds(
                &quote_size,
                &terms.balance_grid,
                &[terms.taker_fee],
                &terms.balance_grid,
            ) {
                Opt::Some { value } => Ok((value.worst_debit, value.worst_loss)),
                Opt::None => Err("invalid_order_body_bounds"),
            }
        }
        OrderQtyWire::RfqQuote {
            qty,
            target_cost,
            yes_bid,
            no_bid,
        } => {
            if !terms.is_binary {
                return Err("invalid_order_body_bounds");
            }
            let mut schedules = vec![terms.taker_fee];
            if let Some(mf) = terms.maker_fee {
                schedules.push(mf);
            }
            let mut worst: Option<Q> = None;
            for bid in [yes_bid, no_bid] {
                if !bid.is_positive() {
                    continue;
                }
                let taker_px = terms.full_payout.sub(&bid);
                let Q::Of {
                    sign: Sign::Pos,
                    size: taker_pos,
                } = taker_px
                else {
                    return Err("invalid_quote_bid_price");
                };
                // Conservative contract quantity on the listing's exact `least_fill` grid:
                // contract-count RFQ uses `qty`; target-cost RFQ computes `ceil_grid(tc / (F - bid))`
                // so maker leverage (e.g. `$10` at `$0.90` NO bid => `100` contracts = `$90+` outlay)
                // and non-integer quotients (e.g. `$10 / $0.45 => 23` contracts on 1-lot grid) are
                // always strictly upper-bounded and accepted by `#![no_std]` `binary_order_debit`.
                let contracts = if let Some(ref q) = qty {
                    q.clone()
                } else if let Some(ref tc) = target_cost {
                    let raw = tc.over(Sign::Pos, &taker_pos);
                    exact::amount::Rounding::Up.apply(&terms.least_fill, &raw)
                } else {
                    return Err("unbounded_rfq_exposure");
                };
                let spec = OrderSpec {
                    side: Side::Buy,
                    quantity: contracts,
                    limit: bid,
                    least_fill: terms.least_fill.clone(),
                    price_tick: terms.price_tick.clone(),
                };
                let Opt::Some { value } = binary_order_debit(
                    &spec,
                    &terms.full_payout,
                    &schedules,
                    &terms.balance_grid,
                ) else {
                    return Err("invalid_order_body_bounds");
                };
                worst = Some(match worst {
                    None => value,
                    Some(cur) => cur.max(&value),
                });
            }
            match worst {
                Some(w) => Ok((w.clone(), w)),
                None => Err("quote_bids_both_zero"),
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
                let cs_pos = match &terms.contract_size {
                    Q::Of {
                        sign: Sign::Pos,
                        size,
                    } => size,
                    Q::Zero
                    | Q::Of {
                        sign: Sign::Neg, ..
                    } => {
                        return Err("invalid_order_body_bounds");
                    }
                };
                let effective_qty = qty.mul(&terms.contract_size);
                let effective_least_fill = terms.least_fill.times(cs_pos);
                let max_px = match max_fill_price {
                    Some(value) => Opt::Some { value },
                    None => Opt::None,
                };
                match linear_order_bounds(
                    wire.side,
                    &effective_qty,
                    &effective_least_fill,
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

/// Require the producer's healthy published prefix. EOF is not a cut;
/// later market traffic cannot extend this check or repair a failed writer.
fn catch_up_tape(
    writer: &TapeWriter,
    reader: &mut TapeReader,
    fold: &mut Fold,
) -> Result<(), String> {
    let cut = writer.published_cut()
        .map_err(|err| format!("order-boundary publication: {err}"))?;
    while reader.next_seq() < cut {
        let env = reader
            .read_next()
            .map_err(|err| format!("order-boundary tape catch-up failed: {err}"))?
            .ok_or_else(|| format!("order-boundary EOF at {:?} before {cut:?}", reader.next_seq()))?;
        if env.seq >= cut {
            return Err(format!("order-boundary crossed {cut:?} at {:?}", env.seq));
        }
        if let Some(error) = fold.take(&env).decode_error {
            return Err(format!(
                "order-boundary source decode failed at {}: {error}",
                env.seq.0
            ));
        }
    }
    if reader.next_seq() != cut || fold.view().cut_u64() != cut.0 {
        return Err(format!("order-boundary reader or fold diverged at {cut:?}"));
    }
    Ok(())
}

/// read_next has advanced even when the decoder rejects a record. Never resume
/// from the next sequence after a failure, even on an idle or post-dispatch pass.
fn replay_ready(
    writer: &TapeWriter,
    reader: &mut TapeReader,
    fold: &mut Fold,
    stop: &StopSignal,
) -> bool {
    if let Err(err) = catch_up_tape(writer, reader, fold) {
        eprintln!("capture: {err}");
        stop.trigger("order_boundary_replay_failed");
        return false;
    }
    true
}

/// Persistent length-prefixed TCP protobuf session for `OrderTransport::TwsProto` origins.
struct TwsOrderSession {
    conn: TwsConnection,
    _guard: crate::HandleGuard,
    account: String,
    next_order_id: i32,
    client_id:u32,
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
        // share one `CaptureConfig` without colliding on IBKR Error 326!
        let client_id = match tws_cfg {
            Some(c) => match c.client_id.checked_add(1_000) {
                Some(id) => id,
                None => c.client_id,
            },
            None => 1_042,
        };
        let mut guard_slot = None;
        let mut conn = TwsConnection::connect_interruptible(
            addr,
            versions,
            minimum,
            client_id,
            Duration::from_secs(5),
            Some(Duration::from_millis(250)),
            stop.flag(),
            |sock| {
                guard_slot = Some(stop.register(ShutdownHandle::of(sock)?));
                Ok(())
            },
        )
        .map_err(|err| format!("tws_connect_failed: {err}"))?;
        let guard = guard_slot.ok_or_else(|| "tws_shutdown_guard_missing".to_owned())?;

        let mut account = String::new();
        let mut next_order_id: Option<i32> = None;
        let start = Instant::now();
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
                                return Err("tws_client_id_in_use".to_owned());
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
                        return Err(format!("tws_startup_record_failed: {err}"));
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
                Err(err) => return Err(format!("tws_startup_read_failed: {err}")),
            }
        }
        if account.is_empty() {
            return Err("tws_missing_managed_accounts".to_owned());
        }
        let next_id = next_order_id.ok_or_else(|| "tws_missing_next_valid_id".to_owned())?;
        Ok(Self {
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
        if rule.method == method && endpoint_rule_matches(rule, target) {
            for (ts, asg) in rule.path.split('/').zip(path_only.split('/')) {
                if ts.as_bytes().first() == Some(&b'{')
                    && ts.as_bytes().last() == Some(&b'}')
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

/// Never let an incomplete local message occupy the sole custody fold. Connections
/// that are readable together advance in acceptance order; only a complete frame
/// becomes a request. The tape is rechecked separately before every admission.
#[derive(Default)]
struct OrderInbox {
    partial: Vec<Incoming>,
    complete: VecDeque<PendingSubmission>,
}

impl OrderInbox {
    fn advance(&mut self, incoming: Incoming) {
        match incoming.advance() {
            Ok(Progress::Complete(req)) => self.complete.push_back(req),
            Ok(Progress::Partial(peer)) => self.partial.push(peer),
            Err(err) => eprintln!("capture: incomplete submission: {err}"),
        }
    }

    fn wait(&mut self, listener: &Submissions, poll: &WakeablePoll) -> io::Result<()> {
        let idle = Duration::from_millis(20);
        let accept = if self.partial.is_empty() {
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
            let (ready, _) = poll.wait_many(&fds, wait)?;
            let mut ready = ready.into_iter().peekable();
            let accept = ready.next_if_eq(&0).is_some();
            let now = Instant::now();
            for (i, peer) in std::mem::take(&mut self.partial).into_iter().enumerate() {
                if ready.next_if_eq(&(i + 1)).is_some() || now >= peer.expires() {
                    self.advance(peer);
                } else {
                    self.partial.push(peer);
                }
            }
            accept
        };
        if accept {
            match listener.try_begin() {
                Ok(Some(peer)) => self.advance(peer),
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
        Ok(())
    }
}

/// Serve order submissions on a mode-0600 Unix socket, folding the authoritative tape directly
/// (replay on startup + catch-up before every decision) and dispatching over each venue's
/// declarative [`OrderTransport`] (`http1_tls` or `tws_proto`) with zero venue-name branching.
#[allow(clippy::too_many_arguments)]
pub fn serve_order_boundary(
    submissions: Submissions,
    writer: Arc<TapeWriter>,
    creds: Arc<Credentials>,
    trust: Arc<TrustStore>,
    host_overrides: BTreeMap<String, String>,
    tws_cfg: Option<TwsConfig>,
    governor: Arc<RateGovernor>,
    stop: StopSignal,
    run_id: u64,
) {
    let mut reader = match TapeReader::open(&writer.dir()) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("capture: order-boundary failed to open TapeReader: {err}");
            stop.trigger("order_boundary_replay_failed");
            return;
        }
    };
    let mut fold = Fold::with_blob_store(writer.blob_store());
    if !replay_ready(&writer, &mut reader, &mut fold, &stop) {
        return;
    }
    let (poll, wake) = match WakeablePoll::new() {
        Ok(pair) => pair,
        Err(err) => {
            eprintln!("capture: order-boundary poll: {err}");
            stop.trigger("order_boundary_poll_failed");
            return;
        }
    };
    let _wake = stop.register_wake(wake);

    let mut tws_sessions: BTreeMap<String, TwsOrderSession> = BTreeMap::new();
    let mut http_pool = OrderHttpPool::new();
    http_pool.prewarm(fold.view(), &host_overrides, &trust, &stop);

    let mut inbox = OrderInbox::default();
    while !stop.is_stopped() {
        let Some(pending) = inbox.complete.pop_front() else {
            if !replay_ready(&writer, &mut reader, &mut fold, &stop) {
                return;
            }
            if let Err(err) = inbox.wait(&submissions, &poll) {
                eprintln!("capture: order-boundary poll: {err}");
                stop.trigger("order_boundary_poll_failed");
                return;
            }
            continue;
        };
        if !replay_ready(&writer, &mut reader, &mut fold, &stop) {
            let _ = pending.reply(false, "tape_catchup_failed");
            return;
        }
        handle_order(
            pending,
            &mut reader,
            &mut fold,
            &writer,
            &creds,
            &trust,
            &host_overrides,
            tws_cfg.as_ref(),
            &mut tws_sessions,
            &mut http_pool,
            &governor,
            &stop,
            run_id,
        );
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
    host_overrides: &BTreeMap<String, String>,
    tws_cfg: Option<&TwsConfig>,
    tws_sessions: &mut BTreeMap<String, TwsOrderSession>,
    http_pool: &mut OrderHttpPool,
    governor: &RateGovernor,
    stop: &StopSignal,
    run_id: u64,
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
    let now_utc = utc_from_wall_ns(clock::now().wall_ns);
    let ep_cfg_opt = fold.view().order_endpoint_config(origin, &now_utc).cloned();

    // Resolve target host strictly from runtime `--host` override -> venue's declared `default_host`
    // (or validated `req["host"]` only when `default_host` is empty).
    let resolved_host: String = match host_overrides.get(origin) {
        Some(h) if !h.is_empty() => h.clone(),
        _ => match ep_cfg_opt.as_ref().map(|c| c.default_host.as_str()) {
            Some(h) if !h.is_empty() => h.to_owned(),
            _ => match req.get("host").and_then(Value::as_str) {
                Some(h)
                    if !h.is_empty()
                        && !h
                            .bytes()
                            .any(|b| matches!(b, b'/' | b'\\' | b' ' | b'\r' | b'\n' | b'?')) =>
                {
                    h.to_owned()
                }
                _ => String::new(),
            },
        },
    };

    // Resolve account ID strictly from local state FIRST (never dialing a socket before local
    // allowlist, `admits_sell`, funding, and `--word` checks pass!):
    // - `Http1Tls`: from `Credentials`
    // - `TwsProto`: from existing `TwsOrderSession` -> `req["body"]["account"]` -> existing `View` account.
    let account_owned: String = match ep_cfg_opt.as_ref().map(|c| c.transport) {
        Some(OrderTransport::TwsProto) => {
            if let Some(sess) = tws_sessions.get(&resolved_host) {
                if let Some(body_acct) = req
                    .get("body")
                    .and_then(|b| b.get("account"))
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                {
                    if body_acct != sess.account {
                        refuse_pre_send(
                            pending,
                            writer,
                            stop,
                            client_order_id,
                            origin,
                            &sess.account,
                            "account_mismatch",
                        );
                        return;
                    }
                }
                sess.account.clone()
            } else if let Some(body_acct) = req
                .get("body")
                .and_then(|b| b.get("account"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                body_acct.to_owned()
            } else {
                let mut found = String::new();
                for (o, a, _) in fold.view().accounts().keys() {
                    if o == origin && !a.is_empty() {
                        found = a.clone();
                        break;
                    }
                }
                found
            }
        }
        Some(OrderTransport::Http1Tls) | None => creds.account_id(origin).to_owned(),
    };
    let account = account_owned.as_str();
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
    let Some(ep_cfg) = ep_cfg_opt else {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "missing_venue_terms",
        );
        return;
    };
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

    // Verify declared body idempotency key(s) match outer `client_order_id` when present.
    if let Some(body) = req.get("body").and_then(Value::as_object) {
        for key in &ep_cfg.idempotency_body_keys {
            if let Some(body_cid) = body.get(key.as_str()).and_then(Value::as_str) {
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
        let cancel_target = req
            .get("cancel_client_order_id")
            .and_then(Value::as_str)
            .or_else(|| extract_endpoint_id_param(&ep_cfg, method, target))
            .or_else(|| {
                req.get("body")
                    .and_then(|b| b.get("order_ids"))
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(Value::as_str)
            });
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
        if !matches!(
            fold.view().check_account_conservation(origin, account),
            Verdict::Established { .. }
        ) {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                "account_conservation_refused",
            );
            return;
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

    // Independently derive capacity use from the decoded wire payload and the current source
    // inventory. The caller cannot omit existing reservations or substitute a larger book.
    let liquidity = if is_cancel {
        None
    } else {
        let Some(body) = req.get("body") else {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                account,
                "missing_order_body",
            );
            return;
        };
        match crate::liquidity::admit_wire_liquidity(fold.view(), origin, body, &now_utc) {
            Ok(admission) => Some(admission),
            Err(reason) => {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    &reason,
                );
                return;
            }
        }
    };

    if resolved_host.is_empty() {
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
    if matches!(ep_cfg.transport, OrderTransport::Http1Tls) && creds.get(origin).is_none() {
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
    }

    // For `TwsProto`, lazily connect the persistent TWS session ONLY after all local custody
    // gates have passed, and verify the live broker `ManagedAccounts` matches `account` pre-WAL!
    if matches!(ep_cfg.transport, OrderTransport::TwsProto) {
        let mut ack_ch = "tws";
        if let Some(ch) = ep_cfg.ack_channel.as_deref() {
            ack_ch = ch;
        }
        if !tws_sessions.contains_key(&resolved_host) {
            match TwsOrderSession::connect(&resolved_host, tws_cfg, writer, origin, ack_ch, stop) {
                Ok(sess) => {
                    if !replay_ready(writer, reader, fold, stop) {
                        let _ = pending.reply(false, "tape_catchup_failed");
                        return;
                    }
                    tws_sessions.insert(resolved_host.clone(), sess);
                }
                Err(err) => {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        &err,
                    );
                    return;
                }
            }
        }
        let live_acct = &tws_sessions.get(&resolved_host).expect("connected").account;
        if !account.is_empty() && live_acct != account {
            refuse_pre_send(
                pending,
                writer,
                stop,
                client_order_id,
                origin,
                live_acct,
                "account_mismatch",
            );
            return;
        }
    }

    // For `TwsProto` cancels, pre-resolve the numeric TWS `order_id` BEFORE WAL write so invalid
    // cancel IDs fail cleanly as `PreSendRefused` without writing an intent!
    let resolved_tws_cancel_id: Option<i32> =
        if matches!(ep_cfg.transport, OrderTransport::TwsProto) && is_cancel {
            let raw_id = req
                .get("cancel_client_order_id")
                .and_then(Value::as_str)
                .or_else(|| extract_endpoint_id_param(&ep_cfg, method, target));
            let address = raw_id.and_then(|target| {
                let client = tws_sessions.get(&resolved_host)?.client_id;
                fold.view().cancellation_address(origin, account, &client.to_string(), target)
            });
            let Some(Ok(oid)) = address.map(str::parse::<i32>) else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "invalid_tws_cancel_order_id",
                );
                return;
            };
            Some(oid)
        } else {
            None
        };

    // Collect explicit evidence dependencies cited by the caller (if any) so rolling retention
    // preserves the exact frames supporting this order decision verbatim.
    let mut evidence_seqs: Vec<Seq> = match &liquidity {
        Some(admission) => admission.evidence_seqs.clone(),
        None => Vec::new(), // A cancel consumes no new displayed liquidity.
    };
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
                );
                return;
            };
            let s = Seq(n);
            if !evidence_seqs.contains(&s) {
                evidence_seqs.push(s);
            }
        }
    }

    // 1. Write-ahead F_FULLFSYNC durable typed intent (plus evidence pins) BEFORE touching wire!
    let mut intent_meta = json!({
        "method": method,
        "target": target,
        "body": req.get("body"),
    });
    if let Some(admission) = &liquidity {
        match codec::liquidity::encode_reservation(&admission.reservation) {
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
                );
                return;
            }
        }
    }
    if is_cancel {
        if let Some(client)=req.get("cancel_client_order_id").and_then(Value::as_str) {
            intent_meta["cancel_client_order_id"]=json!(client);
        }
        // The addressed venue order and the cancellation's own client ID
        // occupy distinct namespaces. Retain all batch members, never just #0.
        let mut targets=Vec::new();
        if let Some(target_id)=extract_endpoint_id_param(&ep_cfg,method,target){targets.push(target_id);}
        if let Some(ids)=req.get("body").and_then(|b|b.get("order_ids")).and_then(Value::as_array){
            targets.extend(ids.iter().filter_map(Value::as_str));
        }
        if !targets.is_empty(){intent_meta["cancel_order_ids"]=json!(targets);}
    }
    if let Some(decision) = req.get("economic_decision") {
        intent_meta["economic_decision"] = decision.clone();
    }
    let intent_meta = intent_meta.to_string().into_bytes();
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
    let intent_seq = match writer.append_durable_with_deps(intent, &evidence_seqs) {
        Ok(env) => env.seq.0,
        Err(err) => {
            eprintln!("capture: WAL OrderIntent F_FULLFSYNC failed: {err}");
            stop.trigger("wal_fsync_failed");
            let _ = pending.reply(false, "wal_fsync_failed");
            return;
        }
    };
    // Fold the newly committed intent directly from the tape reader (zero double-fold).
    if !replay_ready(writer, reader, fold, stop) {
        refuse_pre_send(
            pending,
            writer,
            stop,
            client_order_id,
            origin,
            account,
            "tape_catchup_failed",
        );
        return;
    }

    // 2. Check deadline BEFORE connect/signing/encoding.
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

    // 3. Dispatch strictly by the venue's declared `OrderTransport` (zero venue-name switches!).
    let mut probe = WriteProbe::new(
        || clock::now().monotonic_ns,
        deadline_mono,
        deadline_instant,
    );
    let mut response_ns = None;
    let (status, accepted, detail, ack_frames): (
        DispatchStatus,
        bool,
        String,
        Vec<(u16, Vec<u8>)>,
    ) = match ep_cfg.transport {
        OrderTransport::Http1Tls => {
            let priority = if is_cancel {
                Priority::CancelHedge
            } else {
                Priority::OrderSubmit
            };
            if let Err(err) = governor.acquire(origin, priority, stop, Some(deadline_instant)) {
                let reason = match err {
                    crate::governor::AcquireError::Stopped => "stopped_in_rate_governor",
                    crate::governor::AcquireError::DeadlineExpired => {
                        "deadline_expired_in_rate_governor"
                    }
                };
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
            let signer = creds.get(origin).expect("verified pre-WAL");
            let body_bytes = match req.get("body") {
                Some(b) if !b.is_null() => b.to_string().into_bytes(),
                _ => Vec::new(),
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
                );
                return;
            };
            headers.push(Header::plain("Content-Type", "application/json"));

            let (mut conn, handle_guard) = match http_pool.take_or_connect(
                connect_host,
                connect_port,
                trust,
                connect_rem.min(Duration::from_secs(5)),
                stop,
            ) {
                Ok(pair) => pair,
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
                Some(&mut probe),
            );
            if resp_res.is_ok() {
                response_ns = Some(clock::now().monotonic_ns);
                http_pool.put_back(connect_host, connect_port, conn, handle_guard);
            } else {
                drop(handle_guard);
                drop(conn);
            }

            match (written_to_wire, resp_res) {
                (false, Err(err)) => (
                    DispatchStatus::PreSendRefused,
                    false,
                    format!("pre_send_refused: {err}"),
                    Vec::new(),
                ),
                (true, Err(err)) => (
                    DispatchStatus::WireUncertain,
                    true,
                    format!("wire_uncertain: {err}"),
                    Vec::new(),
                ),
                (_, Ok(resp)) => {
                    governor.observe_response(origin, &resp);
                    match resp.status {
                        200..=299 => {
                            let frames = if !resp.body.is_empty() && ep_cfg.ack_channel.is_some() {
                                vec![(resp.status, resp.body)]
                            } else {
                                Vec::new()
                            };
                            (
                                DispatchStatus::Accepted,
                                true,
                                format!("http {}", resp.status),
                                frames,
                            )
                        }
                        // HTTP 409 Conflict can indicate a duplicate accepted order: treat
                        // conservatively as WireUncertain so active reserves are NEVER released!
                        408 | 409 | 429 | 500..=599 => (
                            DispatchStatus::WireUncertain,
                            true,
                            format!("http {} (uncertain)", resp.status),
                            Vec::new(),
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
                            (DispatchStatus::VenueRejected, false, msg, Vec::new())
                        }
                        other => (
                            DispatchStatus::WireUncertain,
                            true,
                            format!("http {other} unexpected"),
                            Vec::new(),
                        ),
                    }
                }
            }
        }
        OrderTransport::TwsProto => {
            let Some(sess) = tws_sessions.get_mut(&resolved_host) else {
                refuse_pre_send(
                    pending,
                    writer,
                    stop,
                    client_order_id,
                    origin,
                    account,
                    "tws_session_missing",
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
                let Some(raw_body) = req.get("body") else {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        "missing_order_body",
                    );
                    return;
                };
                let oid = sess.alloc_order_id();
                match place_order_from_wire_json(oid, account, client_order_id, raw_body) {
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
                );
                return;
            }
            if let Err(err) = sess
                .conn
                .send_frame_tracked(&wire_payload, stop.flag(), &mut probe)
            {
                if probe.attempt().is_none() {
                    refuse_pre_send(
                        pending,
                        writer,
                        stop,
                        client_order_id,
                        origin,
                        account,
                        &format!("tws_pre_send: {err}"),
                    );
                    return;
                }
                tws_sessions.remove(&resolved_host);
                (
                    DispatchStatus::WireUncertain,
                    true,
                    format!("wire_uncertain: tws_send: {err}"),
                    Vec::new(),
                )
            } else {
                let reply = read_tws_response(
                    &mut sess.conn,
                    tws_order_id,
                    is_cancel,
                    deadline_instant,
                    stop,
                );
                response_ns = reply.response_ns;
                if reply.disconnected {
                    tws_sessions.remove(&resolved_host);
                }
                (reply.status, reply.accepted, reply.detail, reply.frames)
            }
        }
    };

    record_outcome(
        writer,
        stop,
        client_order_id,
        origin,
        account,
        status,
        &detail,
    );
    if let Some(ack_ch) = ep_cfg.ack_channel.as_deref() {
        for (frame_kind, ack_body) in ack_frames {
            if let Err(err) = writer.append(Record::Frame {
                stream_id: 0,
                origin: origin.to_owned(),
                channel: ack_ch.to_owned(),
                account: account.to_owned(),
                direction: Direction::In,
                kind: frame_kind,
                payload: ack_body,
            }) {
                eprintln!("capture: record order response: {err}");
                stop.trigger("order_boundary_record_failed");
            }
        }
    }
    if let Some(attempt) = probe.attempt() {
        use intake::transport::{Receipt, WriteOutcome};
        let receipt = Receipt {
            schema: 1,
            intent_seq,
            run_id,
            origin: origin.to_owned(),
            account: account.to_owned(),
            client_order_id: client_order_id.to_owned(),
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
    // A post-write failure stops all subsequent admissions; it must never turn an
    // already dispatched order into a pre-send refusal or free its reserve.
    replay_ready(writer, reader, fold, stop);
    let _ = pending.reply(accepted, &detail);
}

struct TwsReply {
    status: DispatchStatus,
    accepted: bool,
    detail: String,
    frames: Vec<(u16, Vec<u8>)>,
    response_ns: Option<u64>,
    disconnected: bool,
}

// A session also carries unrelated status, warning and market-data frames. Timestamp
// each return before decoding, retaining only the first decisive match for this act.
fn read_tws_response(
    conn: &mut TwsConnection,
    tws_order_id: i32,
    is_cancel: bool,
    deadline_instant: Instant,
    stop: &StopSignal,
) -> TwsReply {
    let mut response_ns = None;
    let mut disconnected = false;
    let mut frames: Vec<(u16, Vec<u8>)> = Vec::new();
    let mut outcome: Option<(DispatchStatus, bool, String)> = None;
    let wait_until = deadline_instant.min(Instant::now() + Duration::from_secs(5));
    while Instant::now() < wait_until && !stop.is_stopped() {
        match conn.read_frame(stop.flag()) {
            Ok(raw) => {
                let received = clock::now().monotonic_ns;
                let decoded = codec::ibkr::decode_v228(&raw);
                frames.push((0, raw));
                if let Ok(msg) = decoded {
                    match msg {
                        TwsMessage::OpenOrder(oo)
                            if !is_cancel
                                && oo.order_id == Some(tws_order_id)
                                && !oo.order.what_if =>
                        {
                            response_ns.get_or_insert(received);
                            outcome = Some((
                                DispatchStatus::Accepted,
                                true,
                                format!("tws accepted order_id={tws_order_id}"),
                            ));
                            break;
                        }
                        TwsMessage::OrderStatus {
                            order_id: Some(id),
                            status: Some(st),
                            ..
                        } if id == tws_order_id => {
                            if is_cancel
                                && matches!(st.as_str(), "Cancelled" | "ApiCancelled" | "Inactive")
                            {
                                response_ns.get_or_insert(received);
                                outcome = Some((
                                    DispatchStatus::Accepted,
                                    true,
                                    format!("tws canceled order_id={tws_order_id}"),
                                ));
                                break;
                            }
                            if !is_cancel
                                && matches!(st.as_str(), "PreSubmitted" | "Submitted" | "Filled")
                            {
                                response_ns.get_or_insert(received);
                                outcome = Some((
                                    DispatchStatus::Accepted,
                                    true,
                                    format!("tws {st} order_id={tws_order_id}"),
                                ));
                            }
                        }
                        TwsMessage::ErrorMessage {
                            id: Some(id),
                            error_code: Some(code),
                            error_msg,
                            ..
                        } if id == tws_order_id => {
                            let mut emsg = String::new();
                            if let Some(m) = error_msg {
                                emsg = m;
                            }
                            if is_cancel && code == 202 {
                                response_ns.get_or_insert(received);
                                outcome = Some((
                                    DispatchStatus::Accepted,
                                    true,
                                    format!("tws 202 canceled order_id={tws_order_id}"),
                                ));
                            } else if !(2100..=2199).contains(&code) && code != 399 {
                                response_ns.get_or_insert(received);
                                outcome = Some((
                                    DispatchStatus::VenueRejected,
                                    false,
                                    format!("tws {code} rejected ({emsg})"),
                                ));
                                break;
                            }
                        }
                        TwsMessage::ManagedAccounts { .. }
                        | TwsMessage::NextValidId { .. }
                        | TwsMessage::ErrorMessage { .. }
                        | TwsMessage::TickPrice { .. }
                        | TwsMessage::TickSize { .. }
                        | TwsMessage::TickString { .. }
                        | TwsMessage::TickGeneric { .. }
                        | TwsMessage::TickSnapshotEnd { .. }
                        | TwsMessage::MarketDataType { .. }
                        | TwsMessage::MarketDepth { .. }
                        | TwsMessage::OrderStatus { .. }
                        | TwsMessage::OpenOrder(_)
                        | TwsMessage::AccountValue { .. }
                        | TwsMessage::PortfolioValue { .. }
                        | TwsMessage::AccountUpdateTime { .. }
                        | TwsMessage::AccountDataEnd { .. }
                        | TwsMessage::ContractData { .. }
                        | TwsMessage::ContractDataEnd { .. }
                        | TwsMessage::ExecutionDetails(_)
                        | TwsMessage::ExecutionDetailsEnd { .. }
                        | TwsMessage::CommissionReport { .. }
                        | TwsMessage::Position { .. }
                        | TwsMessage::PositionEnd
                        | TwsMessage::OpenOrdersEnd
                        | TwsMessage::CompletedOrdersEnd
                        | TwsMessage::AccountSummary { .. }
                        | TwsMessage::AccountSummaryEnd { .. }
                        | TwsMessage::SecDefOptParameter { .. }
                        | TwsMessage::SecDefOptParameterEnd { .. }
                        | TwsMessage::CurrentTime { .. }
                        | TwsMessage::CurrentTimeInMillis { .. }
                        | TwsMessage::ConfigResponse { .. }
                        | TwsMessage::OtherDocumented { .. } => {}
                    }
                }
            }
            Err(err)
                if err.kind() == std::io::ErrorKind::WouldBlock
                    || err.kind() == std::io::ErrorKind::TimedOut =>
            {
                if outcome.is_some() {
                    break;
                }
                continue;
            }
            Err(err) => {
                disconnected = true;
                outcome = Some((
                    DispatchStatus::WireUncertain,
                    true,
                    format!("wire_uncertain: tws_read: {err}"),
                ));
                break;
            }
        }
    }
    let (status, accepted, detail) = match outcome {
        Some(result) => result,
        None => (
            DispatchStatus::WireUncertain,
            true,
            "wire_uncertain: tws_ack_timeout".to_owned(),
        ),
    };
    TwsReply {
        status,
        accepted,
        detail,
        frames,
        response_ns,
        disconnected,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use codec::order_wire::encode_kalshi_rfq_quote;
    use exact::name::{Agreement, Scoped, Source};
    use exact::schema::{Param, ParamValue};
    use view::{Event, RfqAction, RfqDetails, RfqLegSelection, Stamp};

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
        let reply = read_tws_response(&mut conn, 101, true, deadline, &stop);
        assert_eq!(reply.status, DispatchStatus::Accepted);
        assert_eq!(reply.frames.len(), 3);
        let response = reply.response_ns.expect("decisive response");
        let attempt = probe.attempt().expect("write clock");
        assert!(
            attempt.flushed && attempt.start_ns <= attempt.end_ns && attempt.end_ns <= response
        );
        conn.send_frame(&cancel).expect("second request");
        let timeout = read_tws_response(
            &mut conn,
            101,
            true,
            Instant::now() + Duration::from_millis(150),
            &stop,
        );
        assert_eq!(timeout.frames.len(), 1);
        assert_eq!(timeout.status, DispatchStatus::WireUncertain);
        assert!(timeout.response_ns.is_none());
        tx.send(()).expect("release peer");
        assert!(peer.join().expect("join") <= response);
    }

    fn parse_q(s: &str) -> Q {
        read_decimal(s.as_bytes(), Exponents::None).expect("valid Q")
    }

    #[test]
    fn kalshi_rfq_quote_bounds_handle_target_cost_leverage_and_non_integer_lots() {
        let mut view = View::new();
        let st = Stamp {
            wall_ns: 1_797_060_000_000_000_000,
            monotonic_ns: 1,
        };
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let sources_dir = manifest_dir.join("../../rows/sources");
        for ev in codec::terms::load_venue_terms_dir(&sources_dir).expect("load rows/sources") {
            view.apply(1, st, &ev);
        }
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXMVECROSS-TC-1"));
        let source = Source::of(Scoped::of(b"kalshi", b"KXMVECROSS-TC-1"));
        view.apply(
            2,
            st,
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: source,
                params: vec![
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
            },
        );
        view.apply(
            3,
            st,
            &Event::RfqSignal {
                origin: "kalshi".to_owned(),
                listing,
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
            },
        );
        let at = utc_from_wall_ns(st.wall_ns);

        // 1. Exact integer target-cost leverage: $10 @ no_bid=$0.90 => 100 contracts => $90+ outlay.
        let (method, path, body_90) = encode_kalshi_rfq_quote(
            "rfq-tc-bound",
            &parse_q("0.08"),
            &parse_q("0.90"),
            false,
            true,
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

        // 2. Non-integer quotient: $10 / (1 - $0.55) = 22.222... => ceil_grid(1) = 23 contracts
        //    => >= 23 * $0.55 = $12.65 + fee, accepted cleanly by `#![no_std]` binary_order_debit!
        let (method2, path2, body_55) = encode_kalshi_rfq_quote(
            "rfq-tc-bound",
            &parse_q("0.40"),
            &parse_q("0.55"),
            false,
            true,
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
        let (cm, cp) =
            codec::order_wire::encode_kalshi_rfq_quote_cancel("rfq-tc-bound", "quote-42")
                .expect("encode cancel");
        let (cd, cl) =
            recompute_wire_order_bounds_at(Some(&view), "kalshi", "primary", &cm, &cp, None, &at)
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
}
