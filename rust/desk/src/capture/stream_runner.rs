//! Blocking OS stream threads driven by `wire::poll::WakeablePoll`, pre-filter continuity
//! tracking (`PassedOverStatement`), and the clean [`FrameProjector`] seam where `rust/codec`
//! session grammars plug in (`2026-12-07-capture.md` §§3.2, 3.3, 3.6, 3.7).
//!
//! No origin shapes any code in this module. Every stream runs by its closed [`StreamForm`] and
//! [`TransportKind`] on a dedicated blocking OS thread, waiting simultaneously on its live socket
//! and its supervisor wake pipe (`wire::poll::WakeablePoll`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::mpsc::{Receiver, Sender, TryRecvError};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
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
use wire::ws::{self, ControlFrame, FilterDecision, FilteredDelivery, Message, OutboundMessage};

use crate::capture::graph::{in_hash_class, GraphDelta};
use crate::capture::plan::{PlanEntry, RootRule, TransportConfig, TransportKind};
use crate::capture::statements::{
    ActIntent, HandoffResult, OutcomeKind, PassedOverStatement, SeqSpan, CHANNEL_PASSED_OVER,
};
use crate::capture::supervisor::{SyncedActWitness, UnitSendToken};
use crate::capture::ProjectorFactoryFn;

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
/// been durably synced (`receipt.sync()`). Carries the unforgeable linear [`SyncedActWitness`].
#[derive(Debug)]
pub enum StreamCommand {
    /// Execute an already-authorized, durably synced [`ActIntent`] backed by its linear witness.
    SendAuthorized { witness: SyncedActWitness },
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

    /// Project one received HTTP response equivariantly with the exact `request_target` that
    /// produced it (so offset/cursor continuation derives purely from request + response bytes
    /// with zero hidden mutable per-projector state).
    fn project_response(&mut self, _request_target: &str, bytes: &[u8]) -> FrameProjection {
        self.project_bytes(bytes)
    }

    /// Project a complete HTTP/1.1 response carrying its authoritative HTTP status code.
    /// Non-2xx error responses never emit catalog graph deltas or advance pagination cursors.
    fn project_http_response(
        &mut self,
        status: u16,
        request_target: &str,
        bytes: &[u8],
    ) -> FrameProjection {
        if !(200..=299).contains(&status) {
            return FrameProjection {
                subscription_id: None,
                seq: SeqField::Unreadable,
                subject_key: None,
                used_field_dependencies: Vec::new(),
                next_cursor: None,
                graph_deltas: Vec::new(),
                ack_correlation_id: None,
            };
        }
        self.project_response(request_target, bytes)
    }

    /// Select one target filename from a raw directory listing (e.g. RFC 959 FTP `NLST`).
    /// Defaults to the lexicographically greatest non-empty entry; origin grammars with structured
    /// naming conventions override this without leaking into `stream_runner`.
    fn select_directory_entry(&self, listing_bytes: &[u8]) -> Result<Option<String>, String> {
        let entries = codec::catalog_sources::parse_ftp_nlst_entries(listing_bytes)
            .map_err(|err| err.to_string())?;
        Ok(entries.into_iter().max())
    }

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

    /// Clock-equivariant form of [`Self::encode_intent_correlated`] evaluated at the exact
    /// pre-write transport `gate_at: Stamp` (used by grammars whose outbound frames carry
    /// signed timestamps/JWTs, eliminating ambient wall clocks).
    fn encode_intent_correlated_at(
        &mut self,
        intent: &ActIntent,
        _gate_at: Stamp,
    ) -> Result<Option<(OutboundPayload, Option<String>)>, String> {
        self.encode_intent_correlated(intent)
    }

    /// Encode an authorized [`ActIntent`] into an ordered batch of one or more outbound transport
    /// units (e.g. multi-subject IBKR `ReqMktData`, or `[CancelMktDepth, ReqMktDepth]` slot
    /// rotation). Defaults to wrapping [`Self::encode_intent_correlated`].
    fn encode_intent_batch(
        &mut self,
        intent: &ActIntent,
    ) -> Result<Vec<(OutboundPayload, Option<String>)>, String> {
        match self.encode_intent_correlated(intent)? {
            Some(pair) => Ok(vec![pair]),
            None => Ok(Vec::new()),
        }
    }

    /// Clock-equivariant form of [`Self::encode_intent_batch`] evaluated at `gate_at: Stamp`.
    fn encode_intent_batch_at(
        &mut self,
        intent: &ActIntent,
        gate_at: Stamp,
    ) -> Result<Vec<(OutboundPayload, Option<String>)>, String> {
        match self.encode_intent_correlated_at(intent, gate_at)? {
            Some(pair) => Ok(vec![pair]),
            None => Ok(Vec::new()),
        }
    }
}

fn outbound_payload_to_ws(encoded: OutboundPayload) -> Result<OutboundMessage, String> {
    match encoded {
        OutboundPayload::WsText(text) => Ok(OutboundMessage::Plain(Message::Text(text))),
        OutboundPayload::WsBinary(bytes) => Ok(OutboundMessage::Plain(Message::Binary(bytes))),
        OutboundPayload::WsRedactedText {
            wire_text,
            tape_text,
        } => Ok(OutboundMessage::RedactedText {
            wire_text,
            tape_text,
        }),
        OutboundPayload::TwsUnit(_) => Err("TWS payload cannot be sent over WebSocket".to_owned()),
    }
}

/// Linear, move-consumed WebSocket witness that evaluates authority, causal clock order, and
/// grammar encoding (including JWT signing) at the exact pre-write `gate_at: Stamp` inside
/// `wire::ws::Connection::send_authorized`.
struct DeferredWsBatchFirst<'a> {
    witness: SyncedActWitness,
    projector: &'a mut dyn FrameProjector,
    first_corr_out: &'a mut Option<String>,
    remaining_out: &'a mut Vec<(UnitSendToken, OutboundPayload, Option<String>)>,
    was_noop_out: &'a mut bool,
}

impl ws::AuthorizedMessage for DeferredWsBatchFirst<'_> {
    type Rejection = String;

    fn materialize_at(self, gate_at: Stamp) -> Result<OutboundMessage, String> {
        if !self.witness.authority().read_only_enforced {
            return Err(format!(
                "attempt {} refused at WS pre-write gate: read_only_enforced=false",
                self.witness.attempt_id()
            ));
        }
        if gate_at.monotonic_ns < self.witness.issued_at().monotonic_ns {
            return Err(format!(
                "attempt {} refused at WS pre-write gate: gate_at monotonic_ns {} precedes issued_at {}",
                self.witness.attempt_id(),
                gate_at.monotonic_ns,
                self.witness.issued_at().monotonic_ns
            ));
        }
        let mut batch = self
            .projector
            .encode_intent_batch_at(self.witness.intent(), gate_at)?;
        if batch.is_empty() {
            *self.was_noop_out = true;
            return Err("no_op_ws_intent".to_owned());
        }
        let rest = batch.split_off(1);
        let (first_payload, first_corr) = batch
            .into_iter()
            .next()
            .ok_or_else(|| "empty batch after split".to_owned())?;
        let first_msg = outbound_payload_to_ws(first_payload)?;
        *self.first_corr_out = first_corr;
        if !rest.is_empty() {
            let tokens = self.witness.split_for_batch(rest.len());
            for (token, (payload, corr)) in tokens.into_iter().zip(rest) {
                self.remaining_out.push((token, payload, corr));
            }
        }
        Ok(first_msg)
    }
}

/// Linear single-unit WebSocket witness for follow-up frames of a multi-unit authorized batch.
struct WitnessedWsUnit {
    token: UnitSendToken,
    payload: OutboundPayload,
}

impl ws::AuthorizedMessage for WitnessedWsUnit {
    type Rejection = String;

    fn materialize_at(self, gate_at: Stamp) -> Result<OutboundMessage, String> {
        if !self.token.read_only_enforced() {
            return Err(format!(
                "attempt {} unit {} refused at WS pre-write gate: read_only_enforced=false",
                self.token.attempt_id(),
                self.token.unit_index()
            ));
        }
        if gate_at.monotonic_ns < self.token.issued_at().monotonic_ns {
            return Err(format!(
                "attempt {} unit {} refused at WS pre-write gate: gate_at precedes issued_at",
                self.token.attempt_id(),
                self.token.unit_index()
            ));
        }
        outbound_payload_to_ws(self.payload)
    }
}

/// Linear single-unit TWS witness consuming one [`UnitSendToken`] derived from [`SyncedActWitness`].
struct WitnessedTwsUnit {
    token: UnitSendToken,
    payload: Vec<u8>,
}

impl tws::AuthorizedUnit for WitnessedTwsUnit {
    type Rejection = String;

    fn materialize_at(self, gate_at: Stamp) -> Result<Vec<u8>, String> {
        if !self.token.read_only_enforced() {
            return Err(format!(
                "attempt {} unit {} refused at TWS pre-write gate: read_only_enforced=false",
                self.token.attempt_id(),
                self.token.unit_index()
            ));
        }
        if gate_at.monotonic_ns < self.token.issued_at().monotonic_ns {
            return Err(format!(
                "attempt {} unit {} refused at TWS pre-write gate: gate_at precedes issued_at",
                self.token.attempt_id(),
                self.token.unit_index()
            ));
        }
        Ok(self.payload)
    }
}

/// Linear, move-consumed HTTP read witness that checks authority and signs auth headers at the
/// exact pre-write `gate_at: Stamp` (after TLS is warm and socket liveness is probed).
struct WitnessedHttpRequest {
    witness: SyncedActWitness,
    entry: PlanEntry,
    host_header: String,
    request_target: String,
}

impl http1::AuthorizedRequest for WitnessedHttpRequest {
    type Rejection = String;

    fn materialize_at(self, gate_at: Stamp) -> Result<http1::Request, String> {
        if !self.witness.authority().read_only_enforced {
            return Err(format!(
                "attempt {} refused at HTTP pre-write gate: read_only_enforced=false",
                self.witness.attempt_id()
            ));
        }
        if !matches!(
            self.witness.intent(),
            ActIntent::PagedRead { .. } | ActIntent::FetchDocument { .. }
        ) {
            return Err(format!(
                "attempt {} refused at HTTP pre-write gate: non-HTTP-read intent",
                self.witness.attempt_id()
            ));
        }
        if gate_at.monotonic_ns < self.witness.issued_at().monotonic_ns {
            return Err(format!(
                "attempt {} refused at HTTP pre-write gate: gate_at monotonic_ns {} precedes issued_at {}",
                self.witness.attempt_id(),
                gate_at.monotonic_ns,
                self.witness.issued_at().monotonic_ns
            ));
        }
        let headers = crate::capture::sign_headers_for_entry(
            &self.entry,
            "GET",
            &self.host_header,
            &self.request_target,
            gate_at.wall_ns,
        )?;
        Ok(http1::Request {
            method: "GET".to_owned(),
            target: self.request_target,
            headers,
            body: Vec::new(),
        })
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
    pub max_upgrade_head_bytes: usize,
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
    let subprotocols: Vec<&str> = match &cfg.entry.subprotocol {
        Some(sp) => vec![sp.as_str()],
        None => Vec::new(),
    };
    let connect_res = ws::Connection::connect_with_limits(
        &receipt,
        &cfg.entry.origin,
        &cfg.entry.channel,
        &cfg.entry.endpoint,
        &cfg.entry.connect_addr,
        &cfg.entry.server_name,
        &cfg.host_header,
        &cfg.target_path,
        &cfg.extra_headers,
        &subprotocols,
        &cfg.trust,
        cfg.connect_timeout,
        cfg.max_message_bytes,
        cfg.max_upgrade_head_bytes,
        clock.clone(),
    );
    let mut conn = match connect_res {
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
                let _ = conn.send_control(ControlFrame::Close(Vec::new()));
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
                        if let Err(err) = conn.send_control(ControlFrame::Pong(payload)) {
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
                        let _ = conn.send_control(ControlFrame::Close(Vec::new()));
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
            Ok(StreamCommand::SendAuthorized { witness }) => {
                let attempt_id = witness.attempt_id();
                let mut first_corr: Option<String> = None;
                let mut remaining: Vec<(UnitSendToken, OutboundPayload, Option<String>)> =
                    Vec::new();
                let mut was_noop = false;
                let first_res = conn.send_authorized(DeferredWsBatchFirst {
                    witness,
                    projector,
                    first_corr_out: &mut first_corr,
                    remaining_out: &mut remaining,
                    was_noop_out: &mut was_noop,
                });
                let mut last_ok: Option<(Seq, Stamp)> = match first_res {
                    Ok((sent_seq, at)) => {
                        if let Some(corr) = first_corr {
                            pending_ws_requests.insert(corr, attempt_id);
                        }
                        Some((sent_seq, at))
                    }
                    Err(ws::SendError::BeforeWire(_)) if was_noop => continue,
                    Err(ws::SendError::BeforeWire(ws::Error::Tape(shut)))
                    | Err(ws::SendError::AfterWrite {
                        cause: ws::Error::Tape(shut),
                        ..
                    }) => return CommandLoop::TapeShut(shut),
                    Err(ws::SendError::BeforeWire(err)) => {
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.to_owned(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::FailedBeforeWire {
                                reason: err.to_string(),
                            },
                            at: clock(),
                        });
                        continue;
                    }
                    Err(ws::SendError::AfterWrite { cause, .. }) => {
                        let reason = cause.to_string();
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
                };
                for (token, payload, correlation_id) in remaining {
                    match conn.send_authorized(WitnessedWsUnit { token, payload }) {
                        Ok((sent_seq, at)) => {
                            if let Some(corr) = correlation_id {
                                pending_ws_requests.insert(corr, attempt_id);
                            }
                            last_ok = Some((sent_seq, at));
                        }
                        Err(ws::SendError::BeforeWire(ws::Error::Tape(shut)))
                        | Err(ws::SendError::AfterWrite {
                            cause: ws::Error::Tape(shut),
                            ..
                        }) => return CommandLoop::TapeShut(shut),
                        Err(ws::SendError::BeforeWire(err)) => {
                            let reason = err.to_string();
                            let _ = events.send(StreamEvent::Handoff {
                                entry_id: entry_id.to_owned(),
                                attempt_id,
                                stream: Some(stream_id),
                                result: HandoffResult::IndeterminateTransport { reason },
                                at: clock(),
                            });
                            last_ok = None;
                            break;
                        }
                        Err(ws::SendError::AfterWrite { cause, .. }) => {
                            let reason = cause.to_string();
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
                if let Some((sent_seq, at)) = last_ok {
                    let _ = events.send(StreamEvent::Handoff {
                        entry_id: entry_id.to_owned(),
                        attempt_id,
                        stream: Some(stream_id),
                        result: HandoffResult::AcceptedByTransport { sent_seq },
                        at,
                    });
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
                Ok(StreamCommand::SendAuthorized { witness }) => {
                    let attempt_id = witness.attempt_id();
                    let batch = match projector.encode_intent_batch_at(witness.intent(), clock()) {
                        Ok(items) if !items.is_empty() => items,
                        Ok(_) => continue,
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
                    let tokens = witness.split_for_batch(batch.len());
                    let mut last_ok: Option<(Seq, Stamp)> = None;
                    let mut any_sent = false;
                    for (token, (encoded, corr_id)) in tokens.into_iter().zip(batch) {
                        let payload = match encoded {
                            OutboundPayload::TwsUnit(p) => p,
                            OutboundPayload::WsText(_)
                            | OutboundPayload::WsBinary(_)
                            | OutboundPayload::WsRedactedText { .. } => {
                                let _ = events.send(StreamEvent::Handoff {
                                    entry_id: entry_id.to_owned(),
                                    attempt_id,
                                    stream: Some(stream_id),
                                    result: if any_sent {
                                        HandoffResult::IndeterminateTransport {
                                            reason: "non-TWS payload mid-batch on TWS stream"
                                                .to_owned(),
                                        }
                                    } else {
                                        HandoffResult::FailedBeforeWire {
                                            reason: "non-TWS payload returned for TWS stream"
                                                .to_owned(),
                                        }
                                    },
                                    at: clock(),
                                });
                                last_ok = None;
                                break;
                            }
                        };
                        match conn.send_unit_authorized(WitnessedTwsUnit { token, payload }) {
                            Ok((sent_seq, at)) => {
                                any_sent = true;
                                if let Some(cid) = corr_id {
                                    pending_tws_requests.insert(cid, attempt_id);
                                }
                                last_ok = Some((sent_seq, at));
                            }
                            Err(tws::SendError::BeforeWire(tws::Error::Tape(shut)))
                            | Err(tws::SendError::AfterWrite {
                                cause: tws::Error::Tape(shut),
                                ..
                            }) => {
                                let _ = events.send(StreamEvent::TapeShut { entry_id, shut });
                                return;
                            }
                            Err(tws::SendError::BeforeWire(err)) => {
                                let reason = err.to_string();
                                let _ = events.send(StreamEvent::Handoff {
                                    entry_id: entry_id.to_owned(),
                                    attempt_id,
                                    stream: Some(stream_id),
                                    result: if any_sent {
                                        HandoffResult::IndeterminateTransport { reason }
                                    } else {
                                        HandoffResult::FailedBeforeWire { reason }
                                    },
                                    at: clock(),
                                });
                                last_ok = None;
                                break;
                            }
                            Err(tws::SendError::AfterWrite { cause, .. }) => {
                                let reason = cause.to_string();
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
                                        let _ =
                                            events.send(StreamEvent::TapeShut { entry_id, shut });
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
                    if let Some((sent_seq, at)) = last_ok {
                        let _ = events.send(StreamEvent::Handoff {
                            entry_id: entry_id.clone(),
                            attempt_id,
                            stream: Some(stream_id),
                            result: HandoffResult::AcceptedByTransport { sent_seq },
                            at,
                        });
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
    PreWriteRejected(String),
    Indeterminate {
        stream_id: Option<StreamId>,
        reason: String,
    },
}

/// Perform one authorized HTTP/1.1-over-TLS read (`PagedRead` or `Document`) consuming its linear
/// [`SyncedActWitness`] at the pre-write `gate_at` boundary.
#[allow(clippy::too_many_arguments)]
pub fn run_http1_read(
    entry: &PlanEntry,
    witness: SyncedActWitness,
    host_header: &str,
    request_target: &str,
    trust: &TrustStore,
    connect_timeout: Duration,
    io_timeout: Duration,
    max_body_bytes: usize,
    framing_limits: http1::FramingLimits,
    receipt: &Receipt,
    clock: Clock,
) -> Result<Http1ReadOk, Http1ReadErr> {
    let attempt_id = witness.attempt_id();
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
    conn.set_limits(framing_limits);
    let stream_id = conn.stream_id();
    match conn.exchange_authorized(
        WitnessedHttpRequest {
            witness,
            entry: entry.clone(),
            host_header: host_header.to_owned(),
            request_target: request_target.to_owned(),
        },
        max_body_bytes,
        http1::ContentDecodePolicy::BuiltInOrRaw,
    ) {
        Ok(resp) => {
            let Some(sent_seq) = resp.sent_seq else {
                let _ = conn.close();
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!("attempt {attempt_id} missing sent_seq after http exchange"),
                });
            };
            let Some(ack_seq) = resp.received_seq else {
                let _ = conn.close();
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!(
                        "attempt {attempt_id} missing received ack_seq after http exchange"
                    ),
                });
            };
            let _ = conn.close();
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
        Err(http1::Error::PreWriteRejected(reason)) => {
            let _ = conn.close();
            Err(Http1ReadErr::PreWriteRejected(reason))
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

/// Perform one authorized HTTP/1.1-over-TLS read reusing a persistent [`http1::KeepAlivePool`]
/// across paged REST sweeps: applies `entry.silence_timeout_ms` to the checked-out warm socket,
/// probes liveness before consuming the linear [`SyncedActWitness`], and signs at exact `gate_at`.
#[allow(clippy::too_many_arguments)]
pub fn run_http1_read_pooled(
    pool: &http1::KeepAlivePool,
    entry: &PlanEntry,
    witness: SyncedActWitness,
    host_header: &str,
    request_target: &str,
    max_body_bytes: usize,
    receipt: &Receipt,
    clock: Clock,
) -> Result<Http1ReadOk, Http1ReadErr> {
    let attempt_id = witness.attempt_id();
    let key = http1::PoolKey {
        connect_addr: entry.connect_addr.clone(),
        server_name: entry.server_name.clone(),
        origin: entry.origin.clone(),
        channel: entry.channel.clone(),
    };
    let io_timeout = Some(Duration::from_millis(entry.silence_timeout_ms));
    match pool.exchange_authorized_with_timeout(
        &key,
        host_header,
        &entry.endpoint,
        receipt,
        clock,
        WitnessedHttpRequest {
            witness,
            entry: entry.clone(),
            host_header: host_header.to_owned(),
            request_target: request_target.to_owned(),
        },
        io_timeout,
        max_body_bytes,
        http1::ContentDecodePolicy::BuiltInOrRaw,
    ) {
        Ok(resp) => {
            let stream_id = resp.stream_id;
            let Some(sent_seq) = resp.sent_seq else {
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!("attempt {attempt_id} missing sent_seq after pooled http"),
                });
            };
            let Some(ack_seq) = resp.received_seq else {
                return Err(Http1ReadErr::Indeterminate {
                    stream_id,
                    reason: format!("attempt {attempt_id} missing ack_seq after pooled http"),
                });
            };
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
        Err(http1::Error::Tape(shut)) => Err(Http1ReadErr::Tape(shut)),
        Err(http1::Error::Connect(reason)) => Err(Http1ReadErr::ConnectFailed(reason)),
        Err(http1::Error::PreWriteRejected(reason)) => Err(Http1ReadErr::PreWriteRejected(reason)),
        Err(http1::Error::AfterWrite {
            stream_id, cause, ..
        }) => Err(Http1ReadErr::Indeterminate {
            stream_id: Some(stream_id),
            reason: format!("attempt {attempt_id} pooled http after write: {cause}"),
        }),
        Err(err) => Err(Http1ReadErr::Indeterminate {
            stream_id: None,
            reason: format!("attempt {attempt_id} pooled http exchange failed: {err}"),
        }),
    }
}

/// Perform one authorized anonymous FTP (RFC 959) passive binary document fetch.
///
/// When `remote_path` ends with `'/'`, lists the directory via passive `NLST`, delegates target
/// filename selection strictly to `projector.select_directory_entry` (zero origin logic here),
/// and retrieves that binary file on the same authenticated FTP session.
#[allow(clippy::too_many_arguments)]
pub fn run_ftp_read(
    entry: &PlanEntry,
    projector: &dyn FrameProjector,
    remote_path: &str,
    connect_timeout: Duration,
    io_timeout: Duration,
    max_file_bytes: usize,
    max_listing_bytes: usize,
    max_control_line_bytes: usize,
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
    session.set_max_control_line_bytes(max_control_line_bytes);
    let target_path = if remote_path.ends_with('/') {
        let listing = session.list_directory(remote_path, connect_timeout, max_listing_bytes)?;
        let chosen = projector
            .select_directory_entry(&listing.raw_bytes)
            .map_err(|err| ftp::Error::Protocol(format!("select directory entry: {err}")))?
            .ok_or_else(|| {
                ftp::Error::Protocol(format!("FTP directory {remote_path:?} returned 0 entries"))
            })?;
        if chosen.starts_with('/') {
            chosen
        } else {
            format!("{remote_path}{chosen}")
        }
    } else {
        remote_path.to_owned()
    };
    let retrieved = session.retrieve_binary(&target_path, connect_timeout, max_file_bytes)?;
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

// --- Stateless Acquisition Effect Protocol Worker Pool (LCF Wave 2 Seam) -------------------------

/// Stateless, linearly witnessed acquisition effect issued exclusively after
/// [`crate::capture::supervisor::Supervisor::issue_act`] commits `capture/act` and calls
/// `receipt.sync()`. Cannot be forged without a [`SyncedActWitness`].
#[derive(Debug)]
pub enum AcquisitionEffect {
    OpenStream {
        entry: PlanEntry,
        witness: SyncedActWitness,
    },
    SendOnStream {
        entry_id: String,
        witness: SyncedActWitness,
    },
    PagedRead {
        entry: PlanEntry,
        witness: SyncedActWitness,
        cursor: Option<String>,
    },
    FetchDocument {
        entry: PlanEntry,
        witness: SyncedActWitness,
    },
    NtpPoll {
        entry: PlanEntry,
        witness: SyncedActWitness,
    },
    CloseStream {
        entry_id: String,
        witness: Option<SyncedActWitness>,
        reason: String,
    },
}

struct LiveStreamWorker {
    tx: Sender<StreamCommand>,
    wake: wire::poll::WakeHandle,
    join: Option<JoinHandle<()>>,
}

/// Stateless pool of protocol workers executing [`AcquisitionEffect`]s across WebSocket, TWS,
/// keep-alive HTTP/1.1, passive FTP, and NTPv4 onto one shared [`Receipt`].
///
/// Owns ZERO policy or supervisor state; every transport bound comes from [`TransportConfig`]
/// and every outbound effect consumes an unforgeable [`SyncedActWitness`].
pub struct ProtocolWorkerPool {
    trust: TrustStore,
    clock: Clock,
    transport_config: TransportConfig,
    http_pool: Arc<http1::KeepAlivePool>,
    projector_factory: ProjectorFactoryFn,
    ev_tx: Sender<StreamEvent>,
    live_streams: BTreeMap<String, LiveStreamWorker>,
    oneshot_workers: Vec<JoinHandle<()>>,
}

impl ProtocolWorkerPool {
    pub fn new(
        trust: TrustStore,
        clock: Clock,
        transport_config: TransportConfig,
        projector_factory: ProjectorFactoryFn,
        ev_tx: Sender<StreamEvent>,
    ) -> Self {
        let framing = http1::FramingLimits {
            max_head_bytes: transport_config.max_http_head_bytes,
            max_chunk_line_bytes: transport_config.max_http_chunk_line_bytes,
        };
        let http_pool = Arc::new(
            http1::KeepAlivePool::new(
                trust.clone(),
                Duration::from_millis(transport_config.connect_timeout_ms),
                None,
                Duration::from_secs(transport_config.http_pool_idle_secs),
                transport_config.http_pool_max_idle_per_key,
            )
            .with_limits(framing),
        );
        Self {
            trust,
            clock,
            transport_config,
            http_pool,
            projector_factory,
            ev_tx,
            live_streams: BTreeMap::new(),
            oneshot_workers: Vec::new(),
        }
    }

    pub fn live_stream_count(&self) -> usize {
        self.live_streams.len()
    }

    pub fn active_oneshot_count(&self) -> usize {
        self.oneshot_workers.len()
    }

    /// Reap all finished one-shot worker threads so long-running sessions never accumulate handles.
    pub fn reap_finished_workers(&mut self) -> usize {
        let mut remaining = Vec::with_capacity(self.oneshot_workers.len());
        let mut reaped = 0usize;
        for worker in self.oneshot_workers.drain(..) {
            if worker.is_finished() {
                let _ = worker.join();
                reaped += 1;
            } else {
                remaining.push(worker);
            }
        }
        self.oneshot_workers = remaining;
        reaped
    }

    /// Remove and join a stream handle whose worker thread has already emitted `StreamEvent::Ended`
    /// or `ConnectFailed`.
    pub fn remove_ended_stream(&mut self, entry_id: &str) {
        if let Some(mut handle) = self.live_streams.remove(entry_id) {
            if let Some(j) = handle.join.take() {
                let _ = j.join();
            }
        }
    }

    /// Execute one stateless, linearly witnessed [`AcquisitionEffect`] against `receipt`.
    pub fn dispatch(&mut self, effect: AcquisitionEffect, receipt: &Receipt) {
        self.reap_finished_workers();
        let connect_timeout = Duration::from_millis(self.transport_config.connect_timeout_ms);
        match effect {
            AcquisitionEffect::OpenStream { entry, witness } => {
                let attempt_id = witness.attempt_id();
                let entry_id = entry.id.clone();
                let Ok((poll, wake)) = wire::poll::WakeablePoll::new() else {
                    return;
                };
                let (cmd_tx, cmd_rx) = std::sync::mpsc::channel();
                let receipt_c = receipt.clone();
                let clock_c = self.clock.clone();
                let ev_c = self.ev_tx.clone();
                let projector = match (self.projector_factory)(&entry) {
                    Ok(p) => p,
                    Err(reason) => {
                        let _ = self.ev_tx.send(StreamEvent::Handoff {
                            entry_id,
                            attempt_id,
                            stream: None,
                            result: HandoffResult::FailedBeforeWire { reason },
                            at: (self.clock)(),
                        });
                        return;
                    }
                };
                let join = match entry.transport {
                    TransportKind::WebSocketTls => {
                        let (host_header, target_path) =
                            crate::capture::split_endpoint_host_and_target(&entry);
                        let extra_headers = match crate::capture::sign_headers_for_entry(
                            &entry,
                            "GET",
                            &host_header,
                            &target_path,
                            (self.clock)().wall_ns,
                        ) {
                            Ok(h) => h,
                            Err(reason) => {
                                let _ = self.ev_tx.send(StreamEvent::Handoff {
                                    entry_id,
                                    attempt_id,
                                    stream: None,
                                    result: HandoffResult::FailedBeforeWire { reason },
                                    at: (self.clock)(),
                                });
                                return;
                            }
                        };
                        let cfg = WsStreamConfig {
                            entry,
                            open_attempt_id: attempt_id,
                            host_header,
                            target_path,
                            extra_headers,
                            trust: self.trust.clone(),
                            connect_timeout,
                            max_message_bytes: self.transport_config.max_ws_message_bytes,
                            max_upgrade_head_bytes: self.transport_config.max_ws_upgrade_head_bytes,
                            flush_passed_over_every: self.transport_config.flush_passed_over_every,
                        };
                        thread::Builder::new()
                            .name(format!("ws-{entry_id}"))
                            .spawn(move || {
                                run_ws_stream(
                                    cfg, receipt_c, clock_c, poll, cmd_rx, ev_c, projector,
                                );
                            })
                    }
                    TransportKind::TwsTcp => {
                        let version_range = match entry.grammar_param_str("version_range") {
                            Ok(Some(vr)) => vr.to_owned(),
                            Ok(None) => {
                                let _ = self.ev_tx.send(StreamEvent::Handoff {
                                    entry_id,
                                    attempt_id,
                                    stream: None,
                                    result: HandoffResult::FailedBeforeWire {
                                        reason:
                                            "TwsTcp entry requires grammar_params.version_range"
                                                .to_owned(),
                                    },
                                    at: (self.clock)(),
                                });
                                return;
                            }
                            Err(reason) => {
                                let _ = self.ev_tx.send(StreamEvent::Handoff {
                                    entry_id,
                                    attempt_id,
                                    stream: None,
                                    result: HandoffResult::FailedBeforeWire { reason },
                                    at: (self.clock)(),
                                });
                                return;
                            }
                        };
                        let cfg = TwsStreamConfig {
                            entry,
                            open_attempt_id: attempt_id,
                            version_range,
                            connect_timeout,
                            max_unit_bytes: self.transport_config.max_tws_unit_bytes,
                        };
                        thread::Builder::new()
                            .name(format!("tws-{entry_id}"))
                            .spawn(move || {
                                run_tws_stream(
                                    cfg, receipt_c, clock_c, poll, cmd_rx, ev_c, projector,
                                );
                            })
                    }
                    TransportKind::Http1Tls | TransportKind::FtpPassive | TransportKind::NtpUdp => {
                        return
                    }
                };
                if let Ok(join) = join {
                    self.live_streams.insert(
                        entry_id,
                        LiveStreamWorker {
                            tx: cmd_tx,
                            wake,
                            join: Some(join),
                        },
                    );
                }
            }
            AcquisitionEffect::SendOnStream { entry_id, witness } => {
                let attempt_id = witness.attempt_id();
                if let Some(handle) = self.live_streams.get(&entry_id) {
                    let _ = handle.tx.send(StreamCommand::SendAuthorized { witness });
                    let _ = handle.wake.wake();
                } else {
                    let _ = self.ev_tx.send(StreamEvent::Handoff {
                        entry_id: entry_id.clone(),
                        attempt_id,
                        stream: None,
                        result: HandoffResult::FailedBeforeWire {
                            reason: format!("no live stream handle open for entry {entry_id:?}"),
                        },
                        at: (self.clock)(),
                    });
                }
            }
            AcquisitionEffect::NtpPoll { entry, witness } => {
                let attempt_id = witness.attempt_id();
                let entry_id_owned = entry.id.clone();
                let receipt_c = receipt.clone();
                let clock_c = self.clock.clone();
                let ev_c = self.ev_tx.clone();
                if let Ok(worker) = thread::Builder::new()
                    .name(format!("ntp-{entry_id_owned}"))
                    .spawn(move || {
                        let gate_at = clock_c();
                        if !matches!(witness.intent(), ActIntent::NtpSync { .. }) {
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned,
                                attempt_id,
                                stream: None,
                                result: HandoffResult::FailedBeforeWire {
                                    reason: format!(
                                        "attempt {attempt_id} refused at NTP pre-write gate: non-NtpSync intent"
                                    ),
                                },
                                at: gate_at,
                            });
                            return;
                        }
                        if let Err(reason) = witness.verify_read_only_at(gate_at, "NTP") {
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned,
                                attempt_id,
                                stream: None,
                                result: HandoffResult::FailedBeforeWire { reason },
                                at: gate_at,
                            });
                            return;
                        }
                        let timeout = Duration::from_millis(entry.silence_timeout_ms);
                        let res = run_ntp_read(&entry, timeout, &receipt_c, clock_c.clone());
                        let at = clock_c();
                        match res {
                            Ok(reading) => {
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned.clone(),
                                    attempt_id,
                                    stream: Some(reading.stream_id),
                                    result: HandoffResult::AcceptedByTransport {
                                        sent_seq: reading.sent_seq,
                                    },
                                    at,
                                });
                                let _ = ev_c.send(StreamEvent::Outcome {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: Some(reading.stream_id),
                                    outcome: OutcomeKind::SettledByOrigin {
                                        ack_seq: reading.reply_seq,
                                    },
                                    at,
                                });
                            }
                            Err(wire::ntp::Error::Tape(shut)) => {
                                let _ = ev_c.send(StreamEvent::TapeShut {
                                    entry_id: entry_id_owned,
                                    shut,
                                });
                            }
                            Err(wire::ntp::Error::AfterSend {
                                stream_id,
                                sent_seq,
                                timed_out,
                                reason: _,
                            }) => {
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned.clone(),
                                    attempt_id,
                                    stream: Some(stream_id),
                                    result: HandoffResult::AcceptedByTransport { sent_seq },
                                    at,
                                });
                                if timed_out {
                                    let _ = ev_c.send(StreamEvent::Outcome {
                                        entry_id: entry_id_owned,
                                        attempt_id,
                                        stream: Some(stream_id),
                                        outcome: OutcomeKind::TimedOut {
                                            after_ms: entry.silence_timeout_ms,
                                        },
                                        at,
                                    });
                                }
                            }
                            Err(err) => {
                                let _ = ev_c.send(StreamEvent::Outcome {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: None,
                                    outcome: OutcomeKind::ConnectFailed(err.to_string()),
                                    at,
                                });
                            }
                        }
                    })
                {
                    self.oneshot_workers.push(worker);
                }
            }
            AcquisitionEffect::PagedRead {
                entry,
                witness,
                cursor,
            } => {
                self.spawn_http_or_ftp(entry, witness, true, cursor, receipt);
            }
            AcquisitionEffect::FetchDocument { entry, witness } => {
                self.spawn_http_or_ftp(entry, witness, false, None, receipt);
            }
            AcquisitionEffect::CloseStream {
                entry_id,
                witness,
                reason,
            } => {
                let attempt_id = witness.as_ref().map(SyncedActWitness::attempt_id);
                if let Some(handle) = self.live_streams.get(&entry_id) {
                    let _ = handle.tx.send(StreamCommand::Stop { attempt_id, reason });
                    let _ = handle.wake.wake();
                }
            }
        }
    }

    fn spawn_http_or_ftp(
        &mut self,
        entry: PlanEntry,
        witness: SyncedActWitness,
        is_paged: bool,
        cursor_override: Option<String>,
        receipt: &Receipt,
    ) {
        let attempt_id = witness.attempt_id();
        let entry_id_owned = entry.id.clone();
        let receipt_c = receipt.clone();
        let clock_c = self.clock.clone();
        let ev_c = self.ev_tx.clone();
        let http_pool_c = self.http_pool.clone();
        let tc = self.transport_config.clone();
        let mut projector = match (self.projector_factory)(&entry) {
            Ok(p) => p,
            Err(reason) => {
                let _ = self.ev_tx.send(StreamEvent::Handoff {
                    entry_id: entry_id_owned,
                    attempt_id,
                    stream: None,
                    result: HandoffResult::FailedBeforeWire { reason },
                    at: (self.clock)(),
                });
                return;
            }
        };

        match entry.transport {
            TransportKind::Http1Tls => {
                let (default_host, default_target) =
                    crate::capture::split_endpoint_host_and_target(&entry);
                let (host_header, request_target) = match cursor_override {
                    Some(ref cur) => {
                        if cur.starts_with("https://") || cur.starts_with("wss://") {
                            crate::capture::split_url_host_and_target(cur, &entry.server_name)
                        } else {
                            (default_host, cur.clone())
                        }
                    }
                    None => (default_host, default_target),
                };
                if let Ok(worker) = thread::Builder::new()
                    .name(format!("http-{entry_id_owned}-{attempt_id}"))
                    .spawn(move || {
                        match run_http1_read_pooled(
                            &http_pool_c,
                            &entry,
                            witness,
                            &host_header,
                            &request_target,
                            tc.max_http_body_bytes,
                            &receipt_c,
                            clock_c.clone(),
                        ) {
                            Ok(ok) => {
                                let at = clock_c();
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned.clone(),
                                    attempt_id,
                                    stream: ok.stream_id,
                                    result: ok.handoff,
                                    at,
                                });
                                let settled_source = match (ok.stream_id, &ok.outcome) {
                                    (Some(sid), OutcomeKind::SettledByOrigin { ack_seq }) => {
                                        Some((sid, *ack_seq))
                                    }
                                    _ => None,
                                };
                                let mut next_cursor: Option<String> = None;
                                if let Some((stream_id, source_seq)) = settled_source {
                                    let proj = projector.project_http_response(
                                        ok.response.status,
                                        &request_target,
                                        &ok.response.body,
                                    );
                                    if !proj.graph_deltas.is_empty() {
                                        let _ = ev_c.send(StreamEvent::GraphDeltas {
                                            entry_id: entry_id_owned.clone(),
                                            stream_id,
                                            source_seq,
                                            deltas: proj.graph_deltas,
                                            at,
                                        });
                                    }
                                    if is_paged {
                                        next_cursor = proj.next_cursor;
                                    }
                                }
                                let _ = ev_c.send(StreamEvent::Outcome {
                                    entry_id: entry_id_owned.clone(),
                                    attempt_id,
                                    stream: ok.stream_id,
                                    outcome: ok.outcome,
                                    at,
                                });
                                if let (Some((stream_id, source_seq)), Some(next_target)) =
                                    (settled_source, next_cursor)
                                {
                                    let _ = ev_c.send(StreamEvent::PageCursor {
                                        entry_id: entry_id_owned,
                                        stream_id,
                                        source_seq,
                                        next_target,
                                        at: clock_c(),
                                    });
                                }
                            }
                            Err(Http1ReadErr::Tape(shut)) => {
                                let _ = ev_c.send(StreamEvent::TapeShut {
                                    entry_id: entry_id_owned,
                                    shut,
                                });
                            }
                            Err(Http1ReadErr::ConnectFailed(reason)) => {
                                let _ = ev_c.send(StreamEvent::Outcome {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: None,
                                    outcome: OutcomeKind::ConnectFailed(reason),
                                    at: clock_c(),
                                });
                            }
                            Err(Http1ReadErr::PreWriteRejected(reason)) => {
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: None,
                                    result: HandoffResult::FailedBeforeWire { reason },
                                    at: clock_c(),
                                });
                            }
                            Err(Http1ReadErr::Indeterminate { stream_id, reason }) => {
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: stream_id,
                                    result: HandoffResult::IndeterminateTransport { reason },
                                    at: clock_c(),
                                });
                            }
                        }
                    })
                {
                    self.oneshot_workers.push(worker);
                }
            }
            TransportKind::FtpPassive => {
                let remote_path = crate::capture::ftp_remote_path(&entry);
                let connect_timeout = Duration::from_millis(tc.connect_timeout_ms);
                let io_timeout = Duration::from_millis(entry.silence_timeout_ms);
                if let Ok(worker) = thread::Builder::new()
                    .name(format!("ftp-{entry_id_owned}"))
                    .spawn(move || {
                        let gate_at = clock_c();
                        if !matches!(witness.intent(), ActIntent::FetchDocument { .. }) {
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned,
                                attempt_id,
                                stream: None,
                                result: HandoffResult::FailedBeforeWire {
                                    reason: format!(
                                        "attempt {attempt_id} refused at FTP pre-write gate: non-FetchDocument intent"
                                    ),
                                },
                                at: gate_at,
                            });
                            return;
                        }
                        if let Err(reason) = witness.verify_read_only_at(gate_at, "FTP") {
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned,
                                attempt_id,
                                stream: None,
                                result: HandoffResult::FailedBeforeWire { reason },
                                at: gate_at,
                            });
                            return;
                        }
                        match run_ftp_read(
                            &entry,
                            &*projector,
                            &remote_path,
                            connect_timeout,
                            io_timeout,
                            tc.max_ftp_file_bytes,
                            tc.max_ftp_listing_bytes,
                            tc.max_ftp_control_line_bytes,
                            &receipt_c,
                            clock_c.clone(),
                        ) {
                            Ok(file) => {
                                let at = clock_c();
                                match file.end {
                                    wire::ftp::TransferEnd::CompletedWith226 { .. } => {
                                        let _ = ev_c.send(StreamEvent::SentOnStream {
                                            entry_id: entry_id_owned.clone(),
                                            stream_id: file.control_stream_id,
                                            sent_seq: file.retr_sent_seq,
                                        });
                                        let _ = ev_c.send(StreamEvent::Handoff {
                                            entry_id: entry_id_owned.clone(),
                                            attempt_id,
                                            stream: Some(file.data_stream_id),
                                            result: HandoffResult::AcceptedByTransport {
                                                sent_seq: file.retr_sent_seq,
                                            },
                                            at,
                                        });
                                        let proj = projector.project_bytes(&file.bytes);
                                        if !proj.graph_deltas.is_empty() {
                                            let _ = ev_c.send(StreamEvent::GraphDeltas {
                                                entry_id: entry_id_owned.clone(),
                                                stream_id: file.data_stream_id,
                                                source_seq: file.transfer_end_seq,
                                                deltas: proj.graph_deltas,
                                                at,
                                            });
                                        }
                                        let _ = ev_c.send(StreamEvent::Outcome {
                                            entry_id: entry_id_owned,
                                            attempt_id,
                                            stream: Some(file.data_stream_id),
                                            outcome: OutcomeKind::SettledByOrigin {
                                                ack_seq: file.transfer_end_seq,
                                            },
                                            at,
                                        });
                                    }
                                    wire::ftp::TransferEnd::EofWithoutPositiveCompletion {
                                        total_bytes,
                                        reply_code,
                                    } => {
                                        let _ = ev_c.send(StreamEvent::Handoff {
                                            entry_id: entry_id_owned,
                                            attempt_id,
                                            stream: Some(file.data_stream_id),
                                            result: HandoffResult::IndeterminateTransport {
                                                reason: format!(
                                                    "ftp transfer ended without positive completion (reply {reply_code}, {total_bytes} bytes)"
                                                ),
                                            },
                                            at,
                                        });
                                    }
                                    wire::ftp::TransferEnd::Interrupted {
                                        total_bytes,
                                        reason,
                                    } => {
                                        let _ = ev_c.send(StreamEvent::Handoff {
                                            entry_id: entry_id_owned,
                                            attempt_id,
                                            stream: Some(file.data_stream_id),
                                            result: HandoffResult::Partial {
                                                bytes_written: total_bytes,
                                                reason: format!(
                                                    "ftp transfer interrupted after {total_bytes} bytes: {reason}"
                                                ),
                                            },
                                            at,
                                        });
                                    }
                                }
                            }
                            Err(wire::ftp::Error::Tape(shut)) => {
                                let _ = ev_c.send(StreamEvent::TapeShut {
                                    entry_id: entry_id_owned,
                                    shut,
                                });
                            }
                            Err(wire::ftp::Error::Connect(reason)) => {
                                let _ = ev_c.send(StreamEvent::Outcome {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: None,
                                    outcome: OutcomeKind::ConnectFailed(reason),
                                    at: clock_c(),
                                });
                            }
                            Err(err) => {
                                let _ = ev_c.send(StreamEvent::Handoff {
                                    entry_id: entry_id_owned,
                                    attempt_id,
                                    stream: None,
                                    result: HandoffResult::IndeterminateTransport {
                                        reason: err.to_string(),
                                    },
                                    at: clock_c(),
                                });
                            }
                        }
                    })
                {
                    self.oneshot_workers.push(worker);
                }
            }
            TransportKind::WebSocketTls | TransportKind::TwsTcp | TransportKind::NtpUdp => {}
        }
    }

    /// Wake every live stream thread to close cleanly (`Why::Desk`), close pooled HTTP sockets,
    /// and join all stream and one-shot worker threads.
    pub fn stop_all(&mut self, reason: &str) {
        let streams = std::mem::take(&mut self.live_streams);
        for (_entry_id, mut handle) in streams {
            let _ = handle.tx.send(StreamCommand::Stop {
                attempt_id: None,
                reason: reason.to_owned(),
            });
            let _ = handle.wake.wake();
            if let Some(j) = handle.join.take() {
                let _ = j.join();
            }
        }
        for worker in self.oneshot_workers.drain(..) {
            let _ = worker.join();
        }
        self.http_pool.close_all();
    }
}
