//! Blocking OS stream threads driven by `wire::poll::WakeablePoll`, pre-filter continuity
//! tracking (`PassedOverStatement`), and the clean [`FrameProjector`] seam where `rust/codec`
//! session grammars plug in (`2026-12-07-capture.md` §§3.2, 3.3, 3.6, 3.7).
//!
//! No origin shapes any code in this module. Every stream runs by its closed [`StreamForm`] and
//! [`TransportKind`] on a dedicated blocking OS thread, waiting simultaneously on its live socket
//! and its supervisor wake pipe (`wire::poll::WakeablePoll`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::mpsc::{Receiver, Sender, TryRecvError};
use std::time::{Duration, Instant};

use tape::receipt::{Clock, Receipt, Shut};
use tape::record::{Seq, Stamp, StreamId};
use wire::auth::Header;
use wire::ftp;
use wire::http1;
use wire::ntp;
use wire::poll::WakeablePoll;
use wire::tls::TrustStore;
use wire::tws;
use wire::ws::{self, FilterDecision, FilteredDelivery, Message};

use crate::capture::graph::{in_hash_class, GraphDelta};
use crate::capture::plan::{PlanEntry, RootRule};
use crate::capture::statements::{
    ActIntent, HandoffResult, OutcomeKind, PassedOverStatement, SeqSpan, CHANNEL_PASSED_OVER,
};

/// Three-valued wire sequence projection so unreadable or malformed sequence numbers are NEVER
/// silently dropped or folded into an unsequenced counter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SeqField {
    /// Grammar/message shape carries no wire sequence number (e.g., Kalshi `ticker`, PMUS WS).
    Unsequenced,
    /// Valid sequence number decoded cleanly from the unit.
    Number(u64),
    /// Sequence field was expected by the grammar but missing or unreadable.
    Unreadable,
}

/// Grammar-level projection of one received transport unit BEFORE any class filter runs.
///
/// This is the exact boundary between `desk record` and `rust/codec`: `codec` supplies these
/// typed projections without making any economic or meaning claim (`2026-12-07-capture.md` §3.3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FrameProjection {
    pub subscription_id: Option<String>,
    pub seq: SeqField,
    pub subject_key: Option<String>,
    pub used_field_dependencies: Vec<String>,
    pub next_cursor: Option<String>,
    pub graph_deltas: Vec<GraphDelta>,
    /// Protocol request-acknowledgement correlation identifier when this unit settles an outbound
    /// request (e.g. Kalshi `id`, PMUS `request_id`, Coinbase `subscriptions`, IBKR `req_id`).
    pub ack_correlation_id: Option<String>,
}

impl FrameProjection {
    pub fn unsequenced_whole() -> Self {
        Self {
            subscription_id: None,
            seq: SeqField::Unsequenced,
            subject_key: None,
            used_field_dependencies: Vec::new(),
            next_cursor: None,
            graph_deltas: Vec::new(),
            ack_correlation_id: None,
        }
    }
}

/// Transport payload produced by a grammar's request encoder for an authorized [`ActIntent`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutboundPayload {
    WsText(String),
    WsBinary(Vec<u8>),
    /// Credential-bearing WebSocket text where the wire string differs from the redacted tape string.
    WsRedactedText {
        wire_text: String,
        tape_text: String,
    },
    TwsUnit(Vec<u8>),
}

/// Command sent from the single supervisor thread to a stream thread after `capture/act` has
/// been durably synced (`receipt.sync()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StreamCommand {
    /// Execute an already-authorized, durably synced [`ActIntent`] on the live transport.
    SendAuthorized { attempt_id: u64, intent: ActIntent },
    /// Stop reading cleanly (`Why::Desk`) and flush final `capture/passed_over` accounting.
    Stop {
        attempt_id: Option<u64>,
        reason: String,
    },
}

/// Event sent from a stream thread back to the single supervisor thread.
#[derive(Debug)]
pub enum StreamEvent {
    Connected {
        entry_id: String,
        open_attempt_id: u64,
        stream_id: StreamId,
        at: Stamp,
    },
    ConnectFailed {
        entry_id: String,
        open_attempt_id: u64,
        reason: String,
        at: Stamp,
    },
    Handoff {
        entry_id: String,
        attempt_id: u64,
        stream: Option<StreamId>,
        result: HandoffResult,
        at: Stamp,
    },
    /// Witnesses a protocol-licensed send on a separate control stream (e.g., RFC 959 FTP `RETR`
    /// on the control stream while file bytes arrive on the passive data stream).
    SentOnStream {
        entry_id: String,
        stream_id: StreamId,
        sent_seq: Seq,
    },
    Outcome {
        entry_id: String,
        attempt_id: u64,
        stream: Option<StreamId>,
        outcome: OutcomeKind,
        at: Stamp,
    },
    GraphDeltas {
        entry_id: String,
        stream_id: StreamId,
        source_seq: Seq,
        deltas: Vec<GraphDelta>,
        at: Stamp,
    },
    PageCursor {
        entry_id: String,
        stream_id: StreamId,
        source_seq: Seq,
        next_target: String,
        at: Stamp,
    },
    Ended {
        entry_id: String,
        stream: Option<StreamId>,
        ended_seq: Option<Seq>,
        why: String,
        at: Stamp,
    },
    TapeShut {
        entry_id: String,
        shut: Shut,
    },
}

/// Seam where `rust/codec` session grammars snap into `desk record` with zero coupling.
pub trait FrameProjector: Send {
    /// Project one received unit into continuity, subject-key, cursor, and graph-delta fields.
    fn project_bytes(&mut self, bytes: &[u8]) -> FrameProjection;

    /// Encode an authorized supervisor [`ActIntent`] into outbound transport bytes.
    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String>;

    /// Encode an authorized [`ActIntent`] together with its optional protocol request correlation
    /// identifier (e.g. Kalshi `id`, PMUS `request_id`, IBKR `req_id`) so an inbound origin reply
    /// settles strictly the matching request attempt.
    fn encode_intent_correlated(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        match self.encode_intent(intent)? {
            Some(payload) => Ok(Some((payload, None))),
            None => Ok(None),
        }
    }
}

/// Default zero-interpretation pass-through projector: treats every unit as whole/unsequenced
/// and encodes explicit JSON subscription/rotation frames when no origin grammar is attached.
#[derive(Debug, Default)]
pub struct WholePassThroughProjector;

impl FrameProjector for WholePassThroughProjector {
    fn project_bytes(&mut self, _bytes: &[u8]) -> FrameProjection {
        FrameProjection::unsequenced_whole()
    }

    fn encode_intent(&mut self, intent: &ActIntent) -> Result<Option<OutboundPayload>, String> {
        match intent {
            ActIntent::Subscribe { entry_id, subjects } => {
                let body = serde_json::json!({
                    "op": "subscribe",
                    "entry_id": entry_id,
                    "subjects": subjects,
                })
                .to_string();
                Ok(Some(OutboundPayload::WsText(body)))
            }
            ActIntent::Unsubscribe { entry_id, subjects } => {
                let body = serde_json::json!({
                    "op": "unsubscribe",
                    "entry_id": entry_id,
                    "subjects": subjects,
                })
                .to_string();
                Ok(Some(OutboundPayload::WsText(body)))
            }
            ActIntent::RotateDepthSlot {
                entry_id,
                slot,
                cancel_subject,
                request_subject,
            } => {
                let body = serde_json::json!({
                    "op": "rotate_depth_slot",
                    "entry_id": entry_id,
                    "slot": slot,
                    "cancel_subject": cancel_subject,
                    "request_subject": request_subject,
                })
                .to_string();
                Ok(Some(OutboundPayload::WsText(body)))
            }
            ActIntent::OpenStream { .. }
            | ActIntent::PagedRead { .. }
            | ActIntent::FetchDocument { .. }
            | ActIntent::NtpSync { .. }
            | ActIntent::CloseStream { .. }
            | ActIntent::StopDesk { .. } => Ok(None),
        }
    }
}

// --- Pre-Filter Continuity & Passed-Over Tracker (§3.7, review §8 Coverage) ----------------------

#[derive(Debug, Clone, Default)]
struct SpanAccumulator {
    first_seq: Option<u64>,
    last_seq: Option<u64>,
    frames_read: u64,
    non_unit_steps: u64,
    unreadable_seq_count: u64,
}

impl SpanAccumulator {
    fn observe_seq(&mut self, seq: SeqField) {
        match seq {
            SeqField::Unsequenced => {}
            SeqField::Unreadable => {
                self.frames_read += 1;
                self.unreadable_seq_count += 1;
            }
            SeqField::Number(n) => {
                self.frames_read += 1;
                match self.last_seq {
                    None => {
                        self.first_seq = Some(n);
                        self.last_seq = Some(n);
                    }
                    Some(prev) => {
                        // Exact unit-step check: BOTH duplicates (n == prev), out-of-order (n < prev),
                        // and gaps (n > prev + 1) increment `non_unit_steps`, so a duplicate and a
                        // dropped unit can NEVER balance each other out!
                        let expected_next = prev.checked_add(1);
                        if expected_next != Some(n) {
                            self.non_unit_steps += 1;
                        }
                        self.last_seq = Some(n);
                    }
                }
            }
        }
    }

    fn to_span(&self, subscription_id: String) -> SeqSpan {
        SeqSpan {
            subscription_id,
            first_seq: self.first_seq,
            last_seq: self.last_seq,
            frames_read: self.frames_read,
            non_unit_steps: self.non_unit_steps,
            unreadable_seq_count: self.unreadable_seq_count,
        }
    }
}

/// Tracks exact pre-filter continuity, breaks, unreadable sequence numbers, passed-over counts,
/// and passed-over field dependencies on a stream (`2026-12-07-capture.md` §3.7).
#[derive(Debug, Clone, Default)]
pub struct PreFilterTracker {
    spans: BTreeMap<String, SpanAccumulator>,
    unsequenced_frames: u64,
    frames_written: u64,
    frames_passed_over: u64,
    bytes_passed_over: u64,
    used_field_dependencies: BTreeSet<String>,
    total_observed: u64,
}

impl PreFilterTracker {
    pub fn new() -> Self {
        Self::default()
    }

    /// Observe one unit BEFORE retention filtering, returning [`FilterDecision::Keep`] or
    /// [`FilterDecision::PassOver`] according to `rule`.
    pub fn observe_and_decide(
        &mut self,
        projection: &FrameProjection,
        payload_bytes: usize,
        rule: &RootRule,
        chosen_legs: Option<&BTreeSet<String>>,
    ) -> FilterDecision {
        self.total_observed += 1;

        match projection.seq {
            SeqField::Unsequenced => {
                self.unsequenced_frames += 1;
            }
            SeqField::Number(_) | SeqField::Unreadable => {
                let sub_key = match &projection.subscription_id {
                    Some(id) => id.clone(),
                    None => "connection".to_owned(),
                };
                self.spans
                    .entry(sub_key)
                    .or_default()
                    .observe_seq(projection.seq);
            }
        }

        let keep = match rule {
            RootRule::Whole | RootRule::OriginSharded { .. } | RootRule::RotatingSlots { .. } => {
                true
            }
            RootRule::HashMod {
                modulus, remainder, ..
            } => match &projection.subject_key {
                Some(key) => in_hash_class(key, *modulus, *remainder),
                // Conservative: units without a subject key (acks, lifecycle heartbeats) are kept.
                None => true,
            },
            RootRule::ChosenLegSet { .. } => match (&projection.subject_key, chosen_legs) {
                (Some(key), Some(set)) => set.contains(key),
                _ => true,
            },
        };

        if keep {
            self.frames_written += 1;
            FilterDecision::Keep
        } else {
            self.frames_passed_over += 1;
            self.bytes_passed_over += u64::try_from(payload_bytes).expect("payload len fits u64");
            for dep in &projection.used_field_dependencies {
                self.used_field_dependencies.insert(dep.clone());
            }
            FilterDecision::PassOver
        }
    }

    pub fn total_observed(&self) -> u64 {
        self.total_observed
    }

    /// True iff every sequenced subscription observed so far had strictly unit-stepped sequence
    /// numbers (`non_unit_steps == 0`, `unreadable_seq_count == 0`, and `last - first + 1 == frames_read`).
    pub fn is_strictly_contiguous(&self) -> bool {
        for acc in self.spans.values() {
            if acc.non_unit_steps > 0 || acc.unreadable_seq_count > 0 {
                return false;
            }
            if let (Some(first), Some(last)) = (acc.first_seq, acc.last_seq) {
                let span_len = match last.checked_sub(first).and_then(|d| d.checked_add(1)) {
                    Some(n) => n,
                    None => return false,
                };
                if span_len != acc.frames_read {
                    return false;
                }
            }
        }
        true
    }

    /// Build the [`PassedOverStatement`] for the current accumulated window without resetting.
    pub fn snapshot_statement(&self, stream: StreamId) -> PassedOverStatement {
        let spans = self
            .spans
            .iter()
            .map(|(sub_id, acc)| acc.to_span(sub_id.clone()))
            .collect();
        PassedOverStatement {
            stream,
            spans,
            unsequenced_frames: self.unsequenced_frames,
            frames_written: self.frames_written,
            frames_passed_over: self.frames_passed_over,
            bytes_passed_over: self.bytes_passed_over,
            used_field_dependencies: self.used_field_dependencies.iter().cloned().collect(),
        }
    }

    /// Emit `capture/passed_over` onto `receipt` if any frames were observed since the last flush,
    /// then reset the window accumulators while preserving `last_seq` continuity per subscription!
    pub fn flush_to_tape(
        &mut self,
        stream: StreamId,
        receipt: &Receipt,
        at: Stamp,
    ) -> Result<Option<Seq>, Shut> {
        if self.total_observed == 0 {
            return Ok(None);
        }
        let stmt = self.snapshot_statement(stream);
        let seq = receipt.state(CHANNEL_PASSED_OVER, stmt.encode(), at)?;

        // Reset counters for next interval, keeping each subscription's last_seq continuity anchor.
        let mut next_spans = BTreeMap::new();
        for (sub_id, acc) in &self.spans {
            if let Some(last) = acc.last_seq {
                next_spans.insert(
                    sub_id.clone(),
                    SpanAccumulator {
                        first_seq: None,
                        last_seq: Some(last),
                        frames_read: 0,
                        non_unit_steps: 0,
                        unreadable_seq_count: 0,
                    },
                );
            }
        }
        self.spans = next_spans;
        self.unsequenced_frames = 0;
        self.frames_written = 0;
        self.frames_passed_over = 0;
        self.bytes_passed_over = 0;
        self.used_field_dependencies.clear();
        self.total_observed = 0;

        Ok(Some(seq))
    }
}

// --- Configuration for Stream Threads ------------------------------------------------------------

pub struct WsStreamConfig {
    pub entry: PlanEntry,
    pub open_attempt_id: u64,
    pub host_header: String,
    pub target_path: String,
    pub extra_headers: Vec<Header>,
    pub trust: TrustStore,
    pub connect_timeout: Duration,
    pub max_message_bytes: usize,
    pub flush_passed_over_every: u64,
}

/// Blocking OS thread runner for an RFC 6455 WebSocket-over-TLS stream.
///
/// Waits simultaneously on its live socket and the supervisor wake pipe (`WakeablePoll`),
/// replies to server `Ping` with `Pong` procedurally, applies pre-filter continuity accounting
/// before retention filtering, enforces `entry.silence_timeout_ms`, and closes cleanly with
/// `Why::Desk` on `StreamCommand::Stop`.
pub fn run_ws_stream(
    cfg: WsStreamConfig,
    receipt: Receipt,
    clock: Clock,
    poll: WakeablePoll,
    commands: Receiver<StreamCommand>,
    events: Sender<StreamEvent>,
    mut projector: Box<dyn FrameProjector>,
) {
    let entry_id = cfg.entry.id.clone();
    let mut conn = match ws::Connection::connect(
        &receipt,
        &cfg.entry.origin,
        &cfg.entry.channel,
        &cfg.entry.endpoint,
        &cfg.entry.connect_addr,
        &cfg.entry.server_name,
        &cfg.host_header,
        &cfg.target_path,
        &cfg.extra_headers,
        &cfg.trust,
        cfg.connect_timeout,
        cfg.max_message_bytes,
        clock.clone(),
    ) {
        Ok(conn) => conn,
        Err(ws::Error::Tape(shut)) => {
            let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
            return;
        }
        Err(err) => {
            let _ = events.send(StreamEvent::ConnectFailed {
                entry_id,
                open_attempt_id: cfg.open_attempt_id,
                reason: err.to_string(),
                at: clock(),
            });
            return;
        }
    };

    let Some(stream_id) = conn.stream_id() else {
        let _ = events.send(StreamEvent::ConnectFailed {
            entry_id,
            open_attempt_id: cfg.open_attempt_id,
            reason: "ws connection opened without stream_id".to_owned(),
            at: clock(),
        });
        return;
    };

    let _ = events.send(StreamEvent::Connected {
        entry_id: entry_id.clone(),
        open_attempt_id: cfg.open_attempt_id,
        stream_id,
        at: clock(),
    });

    let mut tracker = PreFilterTracker::new();
    let mut pending_ws_requests: BTreeMap<String, u64> = BTreeMap::new();
    let silence_limit = Duration::from_millis(cfg.entry.silence_timeout_ms);
    let mut last_inbound = Instant::now();

    loop {
        // 1. Drain any pending supervisor commands first (woken instantaneously via WakeHandle).
        match drain_ws_commands(
            &entry_id,
            stream_id,
            &mut conn,
            &commands,
            &events,
            &mut *projector,
            &mut pending_ws_requests,
            &clock,
        ) {
            CommandLoop::Continue => {}
            CommandLoop::StopDesk { attempt_id, reason } => {
                let stop_at = clock();
                if let Err(shut) = tracker.flush_to_tape(stream_id, &receipt, stop_at) {
                    let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                    return;
                }
                let _ = conn.send(&Message::Close(Vec::new()));
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                if let Some(aid) = attempt_id {
                    let _ = events.send(StreamEvent::Outcome {
                        entry_id: entry_id.clone(),
                        attempt_id: aid,
                        stream: Some(stream_id),
                        outcome: OutcomeKind::StoppedByDesk {
                            at_seq: Seq(stream_id.0 .0),
                            why: reason.clone(),
                        },
                        at: clock(),
                    });
                }
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: format!("desk_stop: {reason}"),
                    at: clock(),
                });
                return;
            }
            CommandLoop::TapeShut(shut) => {
                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                return;
            }
            CommandLoop::TransportFailed(reason) => {
                let _ = tracker.flush_to_tape(stream_id, &receipt, clock());
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: reason,
                    at: clock(),
                });
                return;
            }
        }

        // 2. Compute remaining silence budget and wait on socket + wake pipe.
        let remaining = match silence_limit.checked_sub(last_inbound.elapsed()) {
            Some(rem) => rem,
            None => {
                let at = clock();
                let _ = tracker.flush_to_tape(stream_id, &receipt, at);
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Outcome {
                    entry_id: entry_id.clone(),
                    attempt_id: cfg.open_attempt_id,
                    stream: Some(stream_id),
                    outcome: OutcomeKind::TimedOut {
                        after_ms: cfg.entry.silence_timeout_ms,
                    },
                    at,
                });
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: format!("silence timeout after {}ms", cfg.entry.silence_timeout_ms),
                    at,
                });
                return;
            }
        };

        let ready = match conn.wait(&poll, Some(remaining)) {
            Ok(ready) => ready,
            Err(err) => {
                let at = clock();
                let _ = tracker.flush_to_tape(stream_id, &receipt, at);
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: format!("poll error: {err}"),
                    at,
                });
                return;
            }
        };

        if ready.woken && !ready.socket_readable && !ready.socket_hangup_or_err {
            continue;
        }
        if !ready.socket_readable && !ready.socket_hangup_or_err {
            // Timeout elapsed; next loop iteration will check silence_limit cleanly.
            continue;
        }

        // 3. Read one unit through `recv_filtered` so pre-filter continuity is tracked BEFORE
        //    passing over out-of-class data payloads while keeping 100% of control frames & faults.
        let mut pending_deltas: Vec<GraphDelta> = Vec::new();
        let mut pending_ack_corr: Option<String> = None;
        let recv_res = conn.recv_filtered(|msg| match msg {
            Message::Text(text) => {
                let proj = projector.project_bytes(text.as_bytes());
                if !proj.graph_deltas.is_empty() {
                    pending_deltas.extend(proj.graph_deltas.clone());
                }
                if proj.ack_correlation_id.is_some() {
                    pending_ack_corr = proj.ack_correlation_id.clone();
                }
                tracker.observe_and_decide(&proj, text.len(), &cfg.entry.root_rule, None)
            }
            Message::Binary(bytes) => {
                let proj = projector.project_bytes(bytes);
                if !proj.graph_deltas.is_empty() {
                    pending_deltas.extend(proj.graph_deltas.clone());
                }
                if proj.ack_correlation_id.is_some() {
                    pending_ack_corr = proj.ack_correlation_id.clone();
                }
                tracker.observe_and_decide(&proj, bytes.len(), &cfg.entry.root_rule, None)
            }
            Message::Ping(_) | Message::Pong(_) | Message::Close(_) => FilterDecision::Keep,
        });

        match recv_res {
            Ok(FilteredDelivery::Kept(delivered)) => {
                last_inbound = Instant::now();
                let source_seq_opt = conn.last_received_seq();
                if !pending_deltas.is_empty() {
                    if let Some(source_seq) = source_seq_opt {
                        let _ = events.send(StreamEvent::GraphDeltas {
                            entry_id: entry_id.clone(),
                            stream_id,
                            source_seq,
                            deltas: pending_deltas,
                            at: delivered.at,
                        });
                    }
                }
                // Match inbound protocol acknowledgement strictly against the pending outbound
                // request carrying that exact correlation ID (never settling another attempt!).
                if let (Some(corr), Some(ack_seq)) = (pending_ack_corr, source_seq_opt) {
                    if let Some(settled_attempt) = pending_ws_requests.remove(&corr) {
                        let _ = events.send(StreamEvent::Outcome {
                            entry_id: entry_id.clone(),
                            attempt_id: settled_attempt,
                            stream: Some(stream_id),
                            outcome: OutcomeKind::SettledByOrigin { ack_seq },
                            at: delivered.at,
                        });
                    }
                }
                match delivered.message {
                    Message::Ping(payload) => {
                        // Procedural RFC 6455 Pong reply authorized by the live session.
                        if let Err(err) = conn.send(&Message::Pong(payload)) {
                            match err {
                                ws::Error::Tape(shut) => {
                                    let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                                }
                                ws::Error::Connect(_)
                                | ws::Error::Upgrade(_)
                                | ws::Error::Io(_)
                                | ws::Error::Protocol(_)
                                | ws::Error::Closed => {
                                    let _ = tracker.flush_to_tape(stream_id, &receipt, clock());
                                    let ended_seq = match conn.close_with_seq() {
                                        Ok(seq) => seq,
                                        Err(shut) => {
                                            let _ = events
                                                .send(StreamEvent::TapeShut { entry_id, shut });
                                            return;
                                        }
                                    };
                                    let _ = events.send(StreamEvent::Ended {
                                        entry_id,
                                        stream: Some(stream_id),
                                        ended_seq,
                                        why: format!("pong write failed: {err}"),
                                        at: clock(),
                                    });
                                }
                            }
                            return;
                        }
                    }
                    Message::Close(_) => {
                        let at = clock();
                        let _ = tracker.flush_to_tape(stream_id, &receipt, at);
                        let _ = conn.send(&Message::Close(Vec::new()));
                        let ended_seq = match conn.close_with_seq() {
                            Ok(seq) => seq,
                            Err(shut) => {
                                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                                return;
                            }
                        };
                        let _ = events.send(StreamEvent::Ended {
                            entry_id,
                            stream: Some(stream_id),
                            ended_seq,
                            why: "peer_close_frame".to_owned(),
                            at,
                        });
                        return;
                    }
                    Message::Text(_) | Message::Binary(_) | Message::Pong(_) => {}
                }
            }
            Ok(FilteredDelivery::PassedOver { .. }) => {
                last_inbound = Instant::now();
            }
            Err(ws::Error::Tape(shut)) => {
                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                return;
            }
            Err(ws::Error::Closed) => {
                let at = clock();
                let _ = tracker.flush_to_tape(stream_id, &receipt, at);
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: "origin_closed".to_owned(),
                    at,
                });
                return;
            }
            Err(err) => {
                let at = clock();
                let _ = tracker.flush_to_tape(stream_id, &receipt, at);
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: err.to_string(),
                    at,
                });
                return;
            }
        }

        if cfg.flush_passed_over_every > 0
            && tracker.total_observed() >= cfg.flush_passed_over_every
        {
            if let Err(shut) = tracker.flush_to_tape(stream_id, &receipt, clock()) {
                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                return;
            }
        }
    }
}

enum CommandLoop {
    Continue,
    StopDesk {
        attempt_id: Option<u64>,
        reason: String,
    },
    TapeShut(Shut),
    TransportFailed(String),
}

#[allow(clippy::too_many_arguments)]
fn drain_ws_commands(
    entry_id: &str,
    stream_id: StreamId,
    conn: &mut ws::Connection,
    commands: &Receiver<StreamCommand>,
    events: &Sender<StreamEvent>,
    projector: &mut dyn FrameProjector,
    pending_ws_requests: &mut BTreeMap<String, u64>,
    clock: &Clock,
) -> CommandLoop {
    loop {
        match commands.try_recv() {
            Ok(StreamCommand::Stop { attempt_id, reason }) => {
                return CommandLoop::StopDesk { attempt_id, reason };
            }
            Ok(StreamCommand::SendAuthorized { attempt_id, intent }) => {
                let (encoded, correlation_id) = match projector.encode_intent_correlated(&intent) {
                    Ok(Some(pair)) => pair,
                    Ok(None) => continue,
                    Err(reason) => {
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.to_owned(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::FailedBeforeWire { reason },
                            at: clock(),
                        });
                        continue;
                    }
                };
                let send_res = match encoded {
                    OutboundPayload::WsText(text) => conn.send(&Message::Text(text)),
                    OutboundPayload::WsBinary(bytes) => conn.send(&Message::Binary(bytes)),
                    OutboundPayload::WsRedactedText {
                        wire_text,
                        tape_text,
                    } => conn.send_redacted_text(&wire_text, &tape_text),
                    OutboundPayload::TwsUnit(_) => {
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.to_owned(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::FailedBeforeWire {
                                reason: "TWS payload cannot be sent over WebSocket".to_owned(),
                            },
                            at: clock(),
                        });
                        continue;
                    }
                };
                match send_res {
                    Ok(at) => {
                        let Some(sent_seq) = conn.last_sent_seq() else {
                            let _ = events.send(StreamEvent::Handoff {
                                entry_id: entry_id.to_owned(),
                                attempt_id,
                                stream: Some(stream_id),
                                result: HandoffResult::IndeterminateTransport {
                                    reason: "ws send returned without witnessed sent_seq"
                                        .to_owned(),
                                },
                                at,
                            });
                            continue;
                        };
                        if let Some(corr) = correlation_id {
                            pending_ws_requests.insert(corr, attempt_id);
                        }
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.to_owned(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::AcceptedByTransport { sent_seq },
                            at,
                        });
                    }
                    Err(ws::Error::Tape(shut)) => return CommandLoop::TapeShut(shut),
                    Err(err) => {
                        // A write/flush error can occur AFTER bytes have already left the NIC:
                        // emit `IndeterminateTransport` so external effect stays unresolved!
                        let reason = err.to_string();
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.to_owned(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::IndeterminateTransport {
                                reason: reason.clone(),
                            },
                            at: clock(),
                        });
                        return CommandLoop::TransportFailed(reason);
                    }
                }
            }
            Err(TryRecvError::Empty) => return CommandLoop::Continue,
            Err(TryRecvError::Disconnected) => {
                return CommandLoop::StopDesk {
                    attempt_id: None,
                    reason: "supervisor command channel disconnected".to_owned(),
                };
            }
        }
    }
}

/// Configuration for an IBKR TWS socket stream thread.
pub struct TwsStreamConfig {
    pub entry: PlanEntry,
    pub open_attempt_id: u64,
    pub version_range: String,
    pub connect_timeout: Duration,
    pub max_unit_bytes: usize,
}

/// Blocking OS thread runner for an IBKR TWS API TCP socket (`v100..187 +PACEAPI` or `v226..228`).
pub fn run_tws_stream(
    cfg: TwsStreamConfig,
    receipt: Receipt,
    clock: Clock,
    poll: WakeablePoll,
    commands: Receiver<StreamCommand>,
    events: Sender<StreamEvent>,
    mut projector: Box<dyn FrameProjector>,
) {
    let entry_id = cfg.entry.id.clone();
    let mut conn = match tws::Connection::connect(
        &receipt,
        &cfg.entry.origin,
        &cfg.entry.channel,
        &cfg.entry.endpoint,
        &cfg.entry.connect_addr,
        &cfg.version_range,
        cfg.connect_timeout,
        cfg.max_unit_bytes,
        clock.clone(),
    ) {
        Ok(conn) => conn,
        Err(tws::Error::Tape(shut)) => {
            let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
            return;
        }
        Err(err) => {
            let _ = events.send(StreamEvent::ConnectFailed {
                entry_id,
                open_attempt_id: cfg.open_attempt_id,
                reason: err.to_string(),
                at: clock(),
            });
            return;
        }
    };

    let Some(stream_id) = conn.stream_id() else {
        return;
    };
    let _ = events.send(StreamEvent::Connected {
        entry_id: entry_id.clone(),
        open_attempt_id: cfg.open_attempt_id,
        stream_id,
        at: clock(),
    });

    let silence_limit = Duration::from_millis(cfg.entry.silence_timeout_ms);
    let mut last_inbound = Instant::now();
    let mut pending_tws_requests: std::collections::BTreeMap<String, u64> =
        std::collections::BTreeMap::new();

    loop {
        loop {
            match commands.try_recv() {
                Ok(StreamCommand::Stop { attempt_id, reason }) => {
                    let ended_seq = match conn.close_with_seq() {
                        Ok(seq) => seq,
                        Err(shut) => {
                            let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                            return;
                        }
                    };
                    if let Some(aid) = attempt_id {
                        let _ = events.send(StreamEvent::Outcome {
                            entry_id: entry_id.clone(),
                            attempt_id: aid,
                            stream: Some(stream_id),
                            outcome: OutcomeKind::StoppedByDesk {
                                at_seq: Seq(stream_id.0 .0),
                                why: reason.clone(),
                            },
                            at: clock(),
                        });
                    }
                    let _ = events.send(StreamEvent::Ended {
                        entry_id,
                        stream: Some(stream_id),
                        ended_seq,
                        why: format!("desk_stop: {reason}"),
                        at: clock(),
                    });
                    return;
                }
                Ok(StreamCommand::SendAuthorized { attempt_id, intent }) => {
                    match projector.encode_intent_correlated(&intent) {
                        Ok(Some((OutboundPayload::TwsUnit(payload), corr_id))) => {
                            match conn.send(&payload) {
                                Ok(at) => {
                                    let sent_seq = match conn.last_sent_seq() {
                                        Some(seq) => seq,
                                        None => Seq(stream_id.0 .0),
                                    };
                                    if let Some(cid) = corr_id {
                                        pending_tws_requests.insert(cid, attempt_id);
                                    }
                                    let _ = events.send(StreamEvent::Handoff {
                                        entry_id: entry_id.clone(),
                                        attempt_id,
                                        stream: Some(stream_id),
                                        result: HandoffResult::AcceptedByTransport { sent_seq },
                                        at,
                                    });
                                }
                                Err(tws::Error::Tape(shut)) => {
                                    let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                                    return;
                                }
                                Err(err) => {
                                    // Socket write/flush errors may follow bytes leaving: mark
                                    // indeterminate so external effects remain unresolved until settled.
                                    let reason = err.to_string();
                                    let _ = events.send(StreamEvent::Handoff {
                                        entry_id: entry_id.clone(),
                                        attempt_id,
                                        stream: Some(stream_id),
                                        result: HandoffResult::IndeterminateTransport {
                                            reason: reason.clone(),
                                        },
                                        at: clock(),
                                    });
                                    let ended_seq = match conn.close_with_seq() {
                                        Ok(seq) => seq,
                                        Err(shut) => {
                                            let _ = events
                                                .send(StreamEvent::TapeShut { entry_id, shut });
                                            return;
                                        }
                                    };
                                    let _ = events.send(StreamEvent::Ended {
                                        entry_id,
                                        stream: Some(stream_id),
                                        ended_seq,
                                        why: reason,
                                        at: clock(),
                                    });
                                    return;
                                }
                            }
                        }
                        Ok(Some(_)) => {
                            let _ = events.send(StreamEvent::Handoff {
                                entry_id: entry_id.to_owned(),
                                attempt_id,
                                stream: Some(stream_id),
                                result: HandoffResult::FailedBeforeWire {
                                    reason: "non-TWS payload returned for TWS stream".to_owned(),
                                },
                                at: clock(),
                            });
                        }
                        Ok(None) => {}
                        Err(reason) => {
                            let _ = events.send(StreamEvent::Handoff {
                                entry_id: entry_id.to_owned(),
                                attempt_id,
                                stream: Some(stream_id),
                                result: HandoffResult::FailedBeforeWire { reason },
                                at: clock(),
                            });
                        }
                    }
                }
                Err(TryRecvError::Empty) => break,
                Err(TryRecvError::Disconnected) => {
                    let _ = conn.close();
                    return;
                }
            }
        }

        let remaining = match silence_limit.checked_sub(last_inbound.elapsed()) {
            Some(rem) => rem,
            None => {
                let at = clock();
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Outcome {
                    entry_id: entry_id.clone(),
                    attempt_id: cfg.open_attempt_id,
                    stream: Some(stream_id),
                    outcome: OutcomeKind::TimedOut {
                        after_ms: cfg.entry.silence_timeout_ms,
                    },
                    at,
                });
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: format!(
                        "tws silence timeout after {}ms",
                        cfg.entry.silence_timeout_ms
                    ),
                    at,
                });
                return;
            }
        };

        let ready = match conn.wait(&poll, Some(remaining)) {
            Ok(ready) => ready,
            Err(err) => {
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: format!("tws poll error: {err}"),
                    at: clock(),
                });
                return;
            }
        };

        if !ready.socket_readable && !ready.socket_hangup_or_err {
            continue;
        }

        match conn.recv() {
            Ok(delivered) => {
                last_inbound = Instant::now();
                let proj = projector.project_bytes(&delivered.payload);
                let source_seq_opt = conn.last_received_seq();
                if !proj.graph_deltas.is_empty() {
                    if let Some(source_seq) = source_seq_opt {
                        let _ = events.send(StreamEvent::GraphDeltas {
                            entry_id: entry_id.clone(),
                            stream_id,
                            source_seq,
                            deltas: proj.graph_deltas,
                            at: delivered.at,
                        });
                    }
                }
                if let (Some(corr), Some(ack_seq)) = (proj.ack_correlation_id, source_seq_opt) {
                    if let Some(settled_attempt) = pending_tws_requests.remove(&corr) {
                        let _ = events.send(StreamEvent::Outcome {
                            entry_id: entry_id.clone(),
                            attempt_id: settled_attempt,
                            stream: Some(stream_id),
                            outcome: OutcomeKind::SettledByOrigin { ack_seq },
                            at: delivered.at,
                        });
                    }
                }
            }
            Err(tws::Error::Tape(shut)) => {
                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                return;
            }
            Err(tws::Error::Closed) => {
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: "origin_closed".to_owned(),
                    at: clock(),
                });
                return;
            }
            Err(err) => {
                let ended_seq = match conn.close_with_seq() {
                    Ok(seq) => seq,
                    Err(shut) => {
                        let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                        return;
                    }
                };
                let _ = events.send(StreamEvent::Ended {
                    entry_id,
                    stream: Some(stream_id),
                    ended_seq,
                    why: err.to_string(),
                    at: clock(),
                });
                return;
            }
        }
    }
}

/// Outcome of a completed HTTP/1.1 read on a `PagedRead` or `Document` entry.
#[derive(Debug)]
pub struct Http1ReadOk {
    pub stream_id: Option<StreamId>,
    pub handoff: HandoffResult,
    pub outcome: OutcomeKind,
    pub response: http1::Response,
}

/// Failure details from an HTTP/1.1 read attempt, preserving the pre-wire vs. indeterminate
/// transport boundary.
#[derive(Debug)]
pub enum Http1ReadErr {
    Tape(Shut),
    ConnectFailed(String),
    Indeterminate {
        stream_id: Option<StreamId>,
        reason: String,
    },
}

/// Perform one authorized HTTP/1.1-over-TLS read (`PagedRead` or `Document`) and report handoff
/// and outcome events back to the supervisor.
#[allow(clippy::too_many_arguments)]
pub fn run_http1_read(
    entry: &PlanEntry,
    attempt_id: u64,
    host_header: &str,
    req: &http1::Request,
    trust: &TrustStore,
    connect_timeout: Duration,
    io_timeout: Duration,
    max_body_bytes: usize,
    receipt: &Receipt,
    clock: Clock,
) -> Result<Http1ReadOk, Http1ReadErr> {
    let mut conn = match http1::Connection::connect(
        receipt,
        &entry.origin,
        &entry.channel,
        &entry.endpoint,
        &entry.connect_addr,
        &entry.server_name,
        host_header,
        trust,
        connect_timeout,
        Some(io_timeout),
        clock,
    ) {
        Ok(c) => c,
        Err(http1::Error::Tape(shut)) => return Err(Http1ReadErr::Tape(shut)),
        Err(err) => return Err(Http1ReadErr::ConnectFailed(err.to_string())),
    };
    let stream_id = conn.stream_id();
    match conn.exchange(req, max_body_bytes) {
        Ok(resp) => {
            let Some(sent_seq) = conn.last_sent_seq() else {
                let _ = conn.close();
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!("attempt {attempt_id} missing sent_seq after http exchange"),
                });
            };
            let Some(ack_seq) = conn.last_received_seq() else {
                let _ = conn.close();
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!(
                        "attempt {attempt_id} missing received ack_seq after http exchange"
                    ),
                });
            };
            let _ = conn.close();
            // RFC 9112 §6.3: the request itself was completely sent (`AcceptedByTransport`),
            // while `ConnectionClose` carries no origin completeness guarantee for the response
            // body — so only explicitly framed responses discharge the attempt and permit body
            // projection or cursor derivation.
            let handoff = HandoffResult::AcceptedByTransport { sent_seq };
            let outcome = match &resp.body_end {
                http1::BodyEnd::StatedLength(_)
                | http1::BodyEnd::FinalChunk { .. }
                | http1::BodyEnd::NoBody => OutcomeKind::SettledByOrigin { ack_seq },
                http1::BodyEnd::ConnectionClose { .. } => OutcomeKind::StillOpen,
            };
            Ok(Http1ReadOk {
                stream_id,
                handoff,
                outcome,
                response: resp,
            })
        }
        Err(http1::Error::Tape(shut)) => {
            let _ = conn.close();
            Err(Http1ReadErr::Tape(shut))
        }
        Err(err) => {
            let _ = conn.close();
            Err(Http1ReadErr::Indeterminate {
                stream_id,
                reason: format!("attempt {attempt_id} http exchange failed: {err}"),
            })
        }
    }
}

/// Perform one authorized anonymous FTP (RFC 959) passive binary document fetch.
pub fn run_ftp_read(
    entry: &PlanEntry,
    remote_path: &str,
    connect_timeout: Duration,
    io_timeout: Duration,
    max_file_bytes: usize,
    receipt: &Receipt,
    clock: Clock,
) -> Result<ftp::RetrievedFile, ftp::Error> {
    let mut session = ftp::Session::connect_and_login(
        receipt,
        &entry.origin,
        &entry.channel,
        &entry.endpoint,
        &entry.connect_addr,
        "anonymous",
        &ftp::FtpPassword::Anonymous("semarb@localhost".to_owned()),
        connect_timeout,
        Some(io_timeout),
        clock,
    )?;
    let retrieved = session.retrieve_binary(remote_path, connect_timeout, max_file_bytes)?;
    let _ = session.quit();
    Ok(retrieved)
}

/// Perform one authorized NTPv4 UDP reading and return the outcome.
pub fn run_ntp_read(
    entry: &PlanEntry,
    timeout: Duration,
    receipt: &Receipt,
    clock: Clock,
) -> Result<ntp::Reading, ntp::Error> {
    ntp::exchange(
        receipt,
        &entry.origin,
        &entry.channel,
        &entry.endpoint,
        &entry.connect_addr,
        timeout,
        clock,
    )
}
