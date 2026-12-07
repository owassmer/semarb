//! Single-threaded capture supervisor, local capability gate, centralized allowance ledger,
//! act-before-bytes output commit (`receipt.sync()`), crash recovery from tape, and exact
//! read-trace replay verification (`2026-12-07-capture.md` §§1, 3.1, 3.6, 4;
//! `2026-12-07-capture-review.md` §§2, 4, 8).
//!
//! Theorems directly realized here:
//! - `readTraceCertificateSound`: every policy read passes through [`RecordingView`], recording
//!   exact `(accessor, argument, reply)` entries on `capture/act`.
//! - `emptyGovernanceReadDetectsNewRule`: absent lookups explicitly emit [`TraceReply::Empty`], so
//!   a governance rule added at a later cut flips the recorded reply and invalidates cached reuse.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::ops::Bound;
use std::path::{Path, PathBuf};

use tape::directory::{self, End, Next};
use tape::receipt::{Receipt, Shut};
use tape::record::{Cut, Digest, Record, Seq, Stamp, StreamId, What};

use crate::capture::graph::{
    ClosureResult, GraphDelta, GraphError, ObservationEvidence, SlotRotator, VersionedGraph,
};
use crate::capture::plan::{AllowanceSpec, CapturePlan, EntryAuthority, PlanEntry, PlanError};
use crate::capture::statements::{
    ActIntent, ActStatement, CursorStatement, FrontierStatement, GovernanceRuleStatement,
    GraphDeltaStatement, HandoffResult, HandoffStatement, HostDiskDecision, HostReadingStatement,
    IssuedAuthority, OutcomeKind, OutcomeStatement, PlanStatement, RotationStatement, TraceEntry,
    TraceReply, Trigger, CHANNEL_ACT, CHANNEL_CURSOR, CHANNEL_FRONTIER, CHANNEL_GOVERNANCE,
    CHANNEL_GRAPH_DELTA, CHANNEL_HANDOFF, CHANNEL_HOST, CHANNEL_OUTCOME, CHANNEL_PLAN,
    CHANNEL_ROTATION,
};

/// Closed set of operation names admissible under [`EntryAuthority::ReadOnly`].
pub const READ_ONLY_OPERATIONS: &[&str] = &[
    "open_stream",
    "subscribe",
    "unsubscribe",
    "rotate_depth_slot",
    "paged_read",
    "fetch_document",
    "ntp_sync",
    "close_stream",
    "stop_desk",
];

/// Canonical operation name matching an [`ActIntent`].
pub fn canonical_operation_for_intent(intent: &ActIntent) -> &'static str {
    match intent {
        ActIntent::OpenStream { .. } => "open_stream",
        ActIntent::Subscribe { .. } => "subscribe",
        ActIntent::Unsubscribe { .. } => "unsubscribe",
        ActIntent::RotateDepthSlot { .. } => "rotate_depth_slot",
        ActIntent::PagedRead { .. } => "paged_read",
        ActIntent::FetchDocument { .. } => "fetch_document",
        ActIntent::NtpSync { .. } => "ntp_sync",
        ActIntent::CloseStream { .. } => "close_stream",
        ActIntent::StopDesk { .. } => "stop_desk",
    }
}

/// Output-commit sync mode. Production capture ALWAYS uses [`SyncMode::DurableBeforeBytes`];
/// [`SyncMode::UnsyncedNegativeControl`] exists strictly for the §4/§8 negative-control witness
/// proving that removing explicit `receipt.sync()` causes an observable failure when periodic
/// marks are blocked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SyncMode {
    DurableBeforeBytes,
    UnsyncedNegativeControl,
}

#[derive(Debug)]
pub enum SupervisorError {
    Tape(Shut),
    Directory(directory::Error),
    Plan(PlanError),
    Graph(GraphError),
    AllowanceExhausted {
        key: String,
        reason: String,
    },
    UnknownEntry(String),
    UnknownAllowance(String),
    CorruptStatement {
        seq: Seq,
        channel: String,
        detail: String,
    },
    InvalidEvidenceProvenance {
        context: String,
        detail: String,
    },
    NoPlanOnTape,
}

impl fmt::Display for SupervisorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SupervisorError::Tape(shut) => write!(f, "tape shut: {shut}"),
            SupervisorError::Directory(err) => write!(f, "tape directory error: {err}"),
            SupervisorError::Plan(err) => write!(f, "{err}"),
            SupervisorError::Graph(err) => write!(f, "{err}"),
            SupervisorError::AllowanceExhausted { key, reason } => {
                write!(f, "allowance {key:?} exhausted: {reason}")
            }
            SupervisorError::UnknownEntry(id) => write!(f, "unknown plan entry {id:?}"),
            SupervisorError::UnknownAllowance(key) => write!(f, "unknown allowance key {key:?}"),
            SupervisorError::CorruptStatement {
                seq,
                channel,
                detail,
            } => write!(f, "corrupt {channel} at seq {}: {detail}", seq.0),
            SupervisorError::InvalidEvidenceProvenance { context, detail } => {
                write!(f, "invalid evidence provenance in {context}: {detail}")
            }
            SupervisorError::NoPlanOnTape => {
                write!(f, "tape contains no capture/plan statement")
            }
        }
    }
}

impl std::error::Error for SupervisorError {}

impl From<Shut> for SupervisorError {
    fn from(value: Shut) -> Self {
        SupervisorError::Tape(value)
    }
}

impl From<directory::Error> for SupervisorError {
    fn from(value: directory::Error) -> Self {
        SupervisorError::Directory(value)
    }
}

impl From<PlanError> for SupervisorError {
    fn from(value: PlanError) -> Self {
        SupervisorError::Plan(value)
    }
}

impl From<GraphError> for SupervisorError {
    fn from(value: GraphError) -> Self {
        SupervisorError::Graph(value)
    }
}

// --- Local Capability Gate (§3.1, review §2 & §8) ------------------------------------------------

/// Verifies at the local dispatch boundary that `(issued, intent)` strictly refines the entry's
/// authorized [`EntryAuthority`] BEFORE any bytes touch a transport.
pub fn check_local_capability(
    entry_authority: &EntryAuthority,
    issued: &IssuedAuthority,
    intent: &ActIntent,
) -> Result<(), String> {
    let expected_op = canonical_operation_for_intent(intent);
    if issued.operation != expected_op {
        return Err(format!(
            "issued operation {:?} does not match intent operation {:?}",
            issued.operation, expected_op
        ));
    }

    match entry_authority {
        EntryAuthority::ReadOnly { account } => {
            if !issued.read_only_enforced {
                return Err(
                    "entry is ReadOnly but issued authority has read_only_enforced=false"
                        .to_owned(),
                );
            }
            if issued.max_cash_effect_micros != 0 {
                return Err(format!(
                    "entry is ReadOnly but issued max_cash_effect_micros={} > 0",
                    issued.max_cash_effect_micros
                ));
            }
            if &issued.account != account {
                return Err(format!(
                    "issued account {:?} does not match authorized ReadOnly account {:?}",
                    issued.account, account
                ));
            }
            if !READ_ONLY_OPERATIONS.contains(&issued.operation.as_str()) {
                return Err(format!(
                    "operation {:?} is outside the ReadOnly capability set",
                    issued.operation
                ));
            }
            Ok(())
        }
        EntryAuthority::AuthorizedEffect {
            account,
            max_cash_effect_micros,
            authorization_ref,
        } => {
            if authorization_ref.trim().is_empty() {
                return Err("AuthorizedEffect requires non-empty authorization_ref".to_owned());
            }
            if &issued.account != account {
                return Err(format!(
                    "issued account {:?} does not match authorized account {:?}",
                    issued.account, account
                ));
            }
            if issued.max_cash_effect_micros > *max_cash_effect_micros {
                return Err(format!(
                    "issued cash effect {} exceeds authorized ceiling {}",
                    issued.max_cash_effect_micros, max_cash_effect_micros
                ));
            }
            Ok(())
        }
    }
}

// --- Centralized Allowance Ledger (§3.6) ---------------------------------------------------------

#[derive(Debug, Clone)]
struct AllowanceState {
    spec: AllowanceSpec,
    /// Active concurrent reservations keyed by `attempt_id`.
    in_flight: BTreeMap<u64, u64>,
    /// Sliding-window usage `(attempt_id, mono_ns, cost)` over `spec.window_ms`.
    window_uses: VecDeque<(u64, u64, u64)>,
}

impl AllowanceState {
    fn new(spec: AllowanceSpec) -> Self {
        Self {
            spec,
            in_flight: BTreeMap::new(),
            window_uses: VecDeque::new(),
        }
    }

    fn window_cutoff(&self, now_mono_ns: u64) -> Option<u64> {
        let window_ns = self
            .spec
            .window_ms
            .checked_mul(1_000_000)
            .expect("allowance window_ms in ns fits u64");
        now_mono_ns.checked_sub(window_ns)
    }

    fn prune_window(&mut self, now_mono_ns: u64) {
        let Some(cutoff) = self.window_cutoff(now_mono_ns) else {
            return;
        };
        while let Some(&(_, ts, _)) = self.window_uses.front() {
            if ts < cutoff {
                self.window_uses.pop_front();
            } else {
                break;
            }
        }
    }

    fn current_in_flight(&self) -> u64 {
        let mut total = 0u64;
        for &cost in self.in_flight.values() {
            total = total
                .checked_add(cost)
                .expect("in-flight allowance total fits u64");
        }
        total
    }

    fn current_window_used(&self) -> u64 {
        let mut total = 0u64;
        for &(_, _, cost) in &self.window_uses {
            total = total
                .checked_add(cost)
                .expect("window allowance total fits u64");
        }
        total
    }

    fn check_available(&self, cost: u64, now_mono_ns: u64) -> Result<(), String> {
        let cutoff = self.window_cutoff(now_mono_ns);
        let in_flight = self.current_in_flight();
        let next_in_flight = match in_flight.checked_add(cost) {
            Some(v) => v,
            None => {
                return Err("concurrent allowance overflow".to_owned());
            }
        };
        if next_in_flight > self.spec.max_concurrent {
            return Err(format!(
                "concurrent usage {in_flight} + {cost} > max_concurrent {}",
                self.spec.max_concurrent
            ));
        }

        let mut active_window = 0u64;
        for &(_, ts, used) in &self.window_uses {
            let in_window = match cutoff {
                Some(c) => ts >= c,
                None => true,
            };
            if in_window {
                active_window = active_window
                    .checked_add(used)
                    .expect("active window allowance fits u64");
            }
        }
        let next_window = match active_window.checked_add(cost) {
            Some(v) => v,
            None => {
                return Err("window allowance overflow".to_owned());
            }
        };
        if next_window > self.spec.max_per_window {
            return Err(format!(
                "window usage {active_window} + {cost} > max_per_window {} ({}ms)",
                self.spec.max_per_window, self.spec.window_ms
            ));
        }
        Ok(())
    }

    fn reserve(&mut self, attempt_id: u64, cost: u64, now_mono_ns: u64) -> Result<(), String> {
        self.prune_window(now_mono_ns);
        self.check_available(cost, now_mono_ns)?;
        self.in_flight.insert(attempt_id, cost);
        if cost > 0 {
            self.window_uses.push_back((attempt_id, now_mono_ns, cost));
        }
        Ok(())
    }

    fn release_concurrent(&mut self, attempt_id: u64) {
        self.in_flight.remove(&attempt_id);
    }

    fn refund_refused(&mut self, attempt_id: u64) {
        self.in_flight.remove(&attempt_id);
        self.window_uses.retain(|&(aid, _, _)| aid != attempt_id);
    }
}

/// Centralized allowance ledger owned strictly by the single supervisor thread.
#[derive(Debug, Clone)]
pub struct AllowanceLedger {
    by_key: BTreeMap<String, AllowanceState>,
}

impl AllowanceLedger {
    pub fn from_specs(specs: &[AllowanceSpec]) -> Self {
        let mut by_key = BTreeMap::new();
        for spec in specs {
            by_key.insert(spec.key.clone(), AllowanceState::new(spec.clone()));
        }
        Self { by_key }
    }

    pub fn is_available(
        &self,
        key: &str,
        cost: u64,
        now_mono_ns: u64,
    ) -> Result<bool, SupervisorError> {
        let Some(state) = self.by_key.get(key) else {
            return Err(SupervisorError::UnknownAllowance(key.to_owned()));
        };
        Ok(state.check_available(cost, now_mono_ns).is_ok())
    }

    pub fn reserve(
        &mut self,
        key: &str,
        attempt_id: u64,
        cost: u64,
        now_mono_ns: u64,
    ) -> Result<(), SupervisorError> {
        let Some(state) = self.by_key.get_mut(key) else {
            return Err(SupervisorError::UnknownAllowance(key.to_owned()));
        };
        state
            .reserve(attempt_id, cost, now_mono_ns)
            .map_err(|reason| SupervisorError::AllowanceExhausted {
                key: key.to_owned(),
                reason,
            })
    }

    pub fn release_concurrent(&mut self, key: &str, attempt_id: u64) {
        if let Some(state) = self.by_key.get_mut(key) {
            state.release_concurrent(attempt_id);
        }
    }

    pub fn refund_refused(&mut self, key: &str, attempt_id: u64) {
        if let Some(state) = self.by_key.get_mut(key) {
            state.refund_refused(attempt_id);
        }
    }

    pub fn in_flight_count(&self, key: &str) -> u64 {
        match self.by_key.get(key) {
            Some(state) => state.current_in_flight(),
            None => 0,
        }
    }

    pub fn window_used(&self, key: &str) -> u64 {
        match self.by_key.get(key) {
            Some(state) => state.current_window_used(),
            None => 0,
        }
    }
}

// --- Read-Trace Recording View (`readTraceCertificateSound`, `emptyGovernanceReadDetectsNewRule`)

/// Read-only view of the supervisor's state at an evidenced cut.
/// Every policy query passes through [`RecordingView`] so every reply — including
/// [`TraceReply::Empty`] — is captured verbatim in the act's trace certificate.
pub trait StateView {
    fn query_state(&self, accessor: &str, argument: &str) -> TraceReply;
}

/// Wraps any [`StateView`] and records every accessor call in exact evaluation order.
pub struct RecordingView<'a, V: StateView + ?Sized> {
    inner: &'a V,
    trace: Vec<TraceEntry>,
}

impl<'a, V: StateView + ?Sized> RecordingView<'a, V> {
    pub fn new(inner: &'a V) -> Self {
        Self {
            inner,
            trace: Vec::new(),
        }
    }

    /// Execute one state lookup and record its exact `(accessor, argument, reply)` — including
    /// [`TraceReply::Empty`] when absent.
    pub fn read(&mut self, accessor: &str, argument: &str) -> TraceReply {
        let reply = self.inner.query_state(accessor, argument);
        self.trace.push(TraceEntry {
            accessor: accessor.to_owned(),
            argument: argument.to_owned(),
            reply: reply.clone(),
        });
        reply
    }

    pub fn plan_digest(&mut self) -> TraceReply {
        self.read("plan_digest", "")
    }

    pub fn governance_rule(&mut self, scope_key: &str) -> Option<String> {
        match self.read("governance_rule", scope_key) {
            TraceReply::Empty => None,
            TraceReply::Text(rule) => Some(rule),
            TraceReply::Bool(_)
            | TraceReply::Count(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => None,
        }
    }

    pub fn desired_scope(&mut self, entry_id: &str) -> Option<Vec<String>> {
        match self.read("desired_scope", entry_id) {
            TraceReply::Empty => None,
            TraceReply::List(items) => Some(items),
            TraceReply::Bool(_)
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_) => None,
        }
    }

    pub fn active_scope(&mut self, entry_id: &str) -> Vec<String> {
        match self.read("active_scope", entry_id) {
            TraceReply::List(items) => items,
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_) => Vec::new(),
        }
    }

    pub fn disk_decision(&mut self) -> Option<String> {
        match self.read("disk_decision", "") {
            TraceReply::Text(s) => Some(s),
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Count(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => None,
        }
    }

    pub fn pending_attempt_count(&mut self, entry_id: &str) -> u64 {
        match self.read("pending_attempts", entry_id) {
            TraceReply::Count(n) => n,
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => 0,
        }
    }

    pub fn pending_local_work(&mut self, entry_id: &str) -> u64 {
        match self.read("pending_local_work", entry_id) {
            TraceReply::Count(n) => n,
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => 0,
        }
    }

    pub fn desk_stopped(&mut self) -> bool {
        match self.read("desk_stopped", "") {
            TraceReply::Bool(b) => b,
            TraceReply::Empty
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => false,
        }
    }

    pub fn entry_started(&mut self, entry_id: &str) -> bool {
        match self.read("entry_started", entry_id) {
            TraceReply::Bool(b) => b,
            TraceReply::Empty
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => false,
        }
    }

    pub fn pending_cursor(&mut self, entry_id: &str) -> Option<String> {
        match self.read("pending_cursor", entry_id) {
            TraceReply::Text(target) => Some(target),
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Count(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => None,
        }
    }

    pub fn last_entry_act_mono_ns(&mut self, entry_id: &str) -> Option<u64> {
        match self.read("last_entry_act_mono_ns", entry_id) {
            TraceReply::Count(ns) => Some(ns),
            TraceReply::Empty
            | TraceReply::Bool(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => None,
        }
    }

    pub fn allowance_available(&mut self, key: &str, cost: u64, now_mono_ns: u64) -> bool {
        let arg = format!("{key}:{cost}:{now_mono_ns}");
        match self.read("allowance_available", &arg) {
            TraceReply::Bool(b) => b,
            TraceReply::Empty
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => false,
        }
    }

    pub fn entry_connected(&mut self, entry_id: &str) -> bool {
        match self.read("entry_connected", entry_id) {
            TraceReply::Bool(b) => b,
            TraceReply::Empty
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => false,
        }
    }

    pub fn entry_subscribed(&mut self, entry_id: &str) -> bool {
        match self.read("entry_subscribed", entry_id) {
            TraceReply::Bool(b) => b,
            TraceReply::Empty
            | TraceReply::Count(_)
            | TraceReply::Text(_)
            | TraceReply::Digest(_)
            | TraceReply::List(_) => false,
        }
    }

    pub fn into_trace(self) -> Vec<TraceEntry> {
        self.trace
    }
}

/// Proposed act emitted by a deterministic [`AcquisitionPolicy`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProposedAct {
    pub entry_id: Option<String>,
    pub authority: IssuedAuthority,
    pub intent: ActIntent,
}

/// Pure, deterministic acquisition policy evaluated on `(trigger, applied_cut, clock, view)`.
/// Both live execution and tape replay run the EXACT same [`AcquisitionPolicy`] implementation.
pub trait AcquisitionPolicy {
    fn decide(
        &self,
        trigger: &Trigger,
        applied_cut: Seq,
        clock: Stamp,
        view: &mut RecordingView<'_, dyn StateView>,
    ) -> Option<ProposedAct>;
}

// --- Supervisor State & Attempt Tracking ---------------------------------------------------------

/// Tracked lifecycle of one issued act, keeping the four claims apart (§3.1):
/// durable instruction (`act`), transport hand-off (`handoff`), origin/local outcome (`outcome`),
/// and whether an external effect remains unresolved (`unresolved_external_effect`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrackedAttempt {
    pub act_seq: Seq,
    pub act: ActStatement,
    pub handoff: Option<HandoffStatement>,
    pub outcome: Option<OutcomeStatement>,
    pub unresolved_external_effect: bool,
    /// Orthogonal to `unresolved_external_effect`: true ONLY while a live local worker in the
    /// current process run is actively servicing this attempt on a live transport.
    pub local_work_active: bool,
}

impl TrackedAttempt {
    pub fn is_open(&self) -> bool {
        match &self.outcome {
            None => self.unresolved_external_effect,
            Some(stmt) => match stmt.outcome {
                OutcomeKind::StillOpen => true,
                OutcomeKind::ConnectFailed(_)
                | OutcomeKind::TimedOut { .. }
                | OutcomeKind::StoppedByDesk { .. }
                | OutcomeKind::SettledByOrigin { .. } => self.unresolved_external_effect,
            },
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct SyncedActWitnessInner {
    attempt_id: u64,
    act_seq: Seq,
    synced_cut: Option<Seq>,
    issued_at: Stamp,
    authority: IssuedAuthority,
    intent: ActIntent,
}

/// Unforgeable, single-use linear witness minted exclusively by [`Supervisor::issue_act`]
/// AFTER the local capability gate passes, centralized allowance is reserved, `capture/act`
/// is stated on tape, and `receipt.sync()` establishes the durable output commit.
///
/// Non-`Clone`, non-`Copy`, with private fields: no code outside [`Supervisor::issue_act`]
/// can mint or duplicate a [`SyncedActWitness`]. Moving it into [`ProtocolWorkerPool::dispatch`]
/// and onward into a `wire::*::Authorized*` implementation enforces act-before-bytes at the
/// Rust type level.
#[derive(Debug, PartialEq, Eq)]
pub struct SyncedActWitness(Box<SyncedActWitnessInner>);

impl SyncedActWitness {
    pub fn attempt_id(&self) -> u64 {
        self.0.attempt_id
    }

    pub fn act_seq(&self) -> Seq {
        self.0.act_seq
    }

    pub fn synced_cut(&self) -> Option<Seq> {
        self.0.synced_cut
    }

    pub fn issued_at(&self) -> Stamp {
        self.0.issued_at
    }

    pub fn authority(&self) -> &IssuedAuthority {
        &self.0.authority
    }

    pub fn intent(&self) -> &ActIntent {
        &self.0.intent
    }

    /// Verify read-only authority and causal monotonic ordering (`gate_at >= issued_at`) at a
    /// pre-write transport gate, consuming this linear witness.
    pub fn verify_read_only_at(self, gate_at: Stamp, transport: &str) -> Result<(), String> {
        if !self.0.authority.read_only_enforced {
            return Err(format!(
                "attempt {} refused at {transport} pre-write gate: read_only_enforced=false",
                self.0.attempt_id
            ));
        }
        if gate_at.monotonic_ns < self.0.issued_at.monotonic_ns {
            return Err(format!(
                "attempt {} refused at {transport} pre-write gate: gate_at monotonic_ns {} precedes issued_at {}",
                self.0.attempt_id, gate_at.monotonic_ns, self.0.issued_at.monotonic_ns
            ));
        }
        Ok(())
    }

    /// Consume this act witness linearly and partition it into `count` single-use unit send
    /// tokens (for multi-unit protocol batches such as multi-subject TWS subscribe/rotation).
    pub fn split_for_batch(self, count: usize) -> Vec<UnitSendToken> {
        let inner = self.0;
        let mut out = Vec::with_capacity(count);
        for unit_index in 0..count {
            out.push(UnitSendToken {
                attempt_id: inner.attempt_id,
                act_seq: inner.act_seq,
                synced_cut: inner.synced_cut,
                issued_at: inner.issued_at,
                unit_index,
                unit_count: count,
                read_only_enforced: inner.authority.read_only_enforced,
            });
        }
        out
    }
}

/// Single-use linear token derived by partitioning a [`SyncedActWitness`] for one outbound
/// transport frame inside an authorized multi-unit batch. Non-`Clone`, non-`Copy`.
#[derive(Debug, PartialEq, Eq)]
pub struct UnitSendToken {
    attempt_id: u64,
    act_seq: Seq,
    synced_cut: Option<Seq>,
    issued_at: Stamp,
    unit_index: usize,
    unit_count: usize,
    read_only_enforced: bool,
}

impl UnitSendToken {
    pub fn attempt_id(&self) -> u64 {
        self.attempt_id
    }

    pub fn act_seq(&self) -> Seq {
        self.act_seq
    }

    pub fn synced_cut(&self) -> Option<Seq> {
        self.synced_cut
    }

    pub fn issued_at(&self) -> Stamp {
        self.issued_at
    }

    pub fn unit_index(&self) -> usize {
        self.unit_index
    }

    pub fn unit_count(&self) -> usize {
        self.unit_count
    }

    pub fn read_only_enforced(&self) -> bool {
        self.read_only_enforced
    }
}

/// Result returned by [`Supervisor::issue_act`].
#[derive(Debug, PartialEq, Eq)]
pub enum IssueOutcome {
    /// Durable `capture/act` written and synced (`synced_cut`) BEFORE transport handoff,
    /// returning the single-use linear [`SyncedActWitness`] required by `ProtocolWorkerPool`.
    Issued {
        attempt_id: u64,
        act_seq: Seq,
        synced_cut: Option<Seq>,
        intent: ActIntent,
        witness: SyncedActWitness,
    },
    /// Local capability gate refused the act BEFORE any bytes touched a transport.
    RefusedLocalCapability {
        attempt_id: u64,
        act_seq: Seq,
        handoff_seq: Seq,
        reason: String,
    },
}

/// Maximum recent `(Seq, StreamId)` pairs retained in the sliding evidence ring before evicting
/// unpinned entries (`O(active + 65_536)` RAM cap — `< 4 MiB` even across 100M+ frame tapes).
pub const MAX_SEQ_INDEX_WINDOW: usize = 65_536;

/// Bounded sliding-window index of witnessed wire sequence numbers (`What::Received` / `What::Sent`)
/// that keeps recent frames plus all explicitly pinned unresolved-attempt / active-stream references
/// in strictly bounded memory (`O(active + max_window)`).
#[derive(Debug, Clone)]
struct BoundedSeqIndex {
    max_window: usize,
    recent_order: VecDeque<Seq>,
    recent: BTreeMap<Seq, StreamId>,
    latest_per_stream: BTreeMap<StreamId, Seq>,
    pinned: BTreeMap<Seq, (StreamId, u32)>,
}

impl BoundedSeqIndex {
    fn new(max_window: usize) -> Self {
        Self {
            max_window,
            recent_order: VecDeque::new(),
            recent: BTreeMap::new(),
            latest_per_stream: BTreeMap::new(),
            pinned: BTreeMap::new(),
        }
    }

    fn insert(&mut self, seq: Seq, stream: StreamId) {
        self.latest_per_stream.insert(stream, seq);
        if self.recent.insert(seq, stream).is_none() {
            self.recent_order.push_back(seq);
            while self.recent_order.len() > self.max_window {
                if let Some(oldest) = self.recent_order.pop_front() {
                    self.recent.remove(&oldest);
                }
            }
        }
    }

    fn pin(&mut self, seq: Seq, stream: StreamId) {
        match self.pinned.get_mut(&seq) {
            Some((_, count)) => {
                *count = count.checked_add(1).expect("pin count fits u32");
            }
            None => {
                self.pinned.insert(seq, (stream, 1));
            }
        }
    }

    fn pin_if_witnessed(&mut self, seq: Seq) -> bool {
        if let Some(actual_stream) = self.get(&seq) {
            self.pin(seq, actual_stream);
            true
        } else {
            false
        }
    }

    fn unpin(&mut self, seq: Seq) {
        let remove_entry = match self.pinned.get_mut(&seq) {
            Some((_, count)) => {
                if *count <= 1 {
                    true
                } else {
                    *count -= 1;
                    false
                }
            }
            None => false,
        };
        if remove_entry {
            self.pinned.remove(&seq);
        }
    }

    fn on_stream_ended(&mut self, stream: StreamId) {
        self.latest_per_stream.remove(&stream);
    }

    fn get(&self, seq: &Seq) -> Option<StreamId> {
        if let Some((sid, _)) = self.pinned.get(seq) {
            return Some(*sid);
        }
        if let Some(&sid) = self.recent.get(seq) {
            return Some(sid);
        }
        for (&sid, &latest) in &self.latest_per_stream {
            if latest == *seq {
                return Some(sid);
            }
        }
        None
    }

    fn len(&self) -> usize {
        self.recent.len() + self.pinned.len()
    }

    fn pinned_len(&self) -> usize {
        self.pinned.len()
    }
}

/// Single-owner supervisor holding the plan, versioned graph, governance rules, scopes,
/// centralized allowances, and attempt ledger.
#[derive(Debug, Clone)]
pub struct Supervisor {
    plan: CapturePlan,
    plan_digest: Digest,
    graph: VersionedGraph,
    allowances: AllowanceLedger,
    governance_rules: BTreeMap<String, String>,
    desired_scopes: BTreeMap<String, BTreeSet<String>>,
    active_scopes: BTreeMap<String, BTreeSet<String>>,
    attempts: BTreeMap<u64, TrackedAttempt>,
    active_local_work: BTreeMap<String, BTreeSet<u64>>,
    started_entries: BTreeSet<String>,
    connected_entries: BTreeSet<String>,
    subscribed_entries: BTreeSet<String>,
    pending_cursors: BTreeMap<String, String>,
    last_entry_act_mono_ns: BTreeMap<String, u64>,
    known_sent: BoundedSeqIndex,
    known_received: BoundedSeqIndex,
    known_streams: BTreeMap<StreamId, (String, String)>,
    stream_to_entry: BTreeMap<StreamId, (String, u64)>,
    verified_cuts: BTreeMap<Seq, Digest>,
    tape_dir: Option<PathBuf>,
    desk_stopped: bool,
    next_attempt_id: u64,
    applied_cut: Seq,
    last_disk: Option<HostReadingStatement>,
    last_frontier: Option<FrontierStatement>,
    sync_mode: SyncMode,
}

impl Supervisor {
    /// Construct a fresh supervisor for `plan` (`plan_digest = Digest::of(plan_bytes)`).
    /// Always defaults to [`SyncMode::DurableBeforeBytes`].
    pub fn new(plan: CapturePlan, plan_digest: Digest) -> Result<Self, SupervisorError> {
        plan.validate()?;
        let allowances = AllowanceLedger::from_specs(&plan.allowances);
        let seq_window = plan.transport_config.seq_index_window;
        Ok(Self {
            plan,
            plan_digest,
            graph: VersionedGraph::new(),
            allowances,
            governance_rules: BTreeMap::new(),
            desired_scopes: BTreeMap::new(),
            active_scopes: BTreeMap::new(),
            attempts: BTreeMap::new(),
            active_local_work: BTreeMap::new(),
            started_entries: BTreeSet::new(),
            connected_entries: BTreeSet::new(),
            subscribed_entries: BTreeSet::new(),
            pending_cursors: BTreeMap::new(),
            last_entry_act_mono_ns: BTreeMap::new(),
            known_sent: BoundedSeqIndex::new(seq_window),
            known_received: BoundedSeqIndex::new(seq_window),
            known_streams: BTreeMap::new(),
            stream_to_entry: BTreeMap::new(),
            verified_cuts: BTreeMap::new(),
            tape_dir: None,
            desk_stopped: false,
            next_attempt_id: 1,
            applied_cut: Seq(0),
            last_disk: None,
            last_frontier: None,
            sync_mode: SyncMode::DurableBeforeBytes,
        })
    }

    /// Attach the authenticated tape directory for outer-checkpoint-verified cold segment lookup
    /// on [`BoundedSeqIndex`] cache miss.
    pub fn set_tape_dir(&mut self, tape_dir: impl Into<PathBuf>) {
        self.tape_dir = Some(tape_dir.into());
    }

    /// Record a chain-authenticated [`Cut`] observed from `receipt.sync()` or an outer
    /// `directory::Reader::open` scan so cold cache-miss lookups bind strictly to the verified
    /// hash chain rooted at `Seq(0)`.
    pub fn record_verified_cut(&mut self, cut: Cut) {
        self.verified_cuts.insert(cut.next, cut.digest);
    }

    /// True iff any started non-streaming entry declaring `refresh_every_secs` is due for a
    /// periodic re-poll at `now_mono_ns` with zero active local work and no pending cursor.
    pub fn has_due_refresh_entry(&self, now_mono_ns: u64) -> bool {
        if self.desk_stopped {
            return false;
        }
        self.plan.entries.iter().any(|entry| {
            let Some(secs) = entry.refresh_every_secs else {
                return false;
            };
            if secs == 0
                || matches!(
                    entry.transport,
                    crate::capture::plan::TransportKind::WebSocketTls
                        | crate::capture::plan::TransportKind::TwsTcp
                )
            {
                return false;
            }
            if !self.started_entries.contains(&entry.id)
                || self.pending_cursors.contains_key(&entry.id)
                || self.governance_rules.get(&entry.id).map(String::as_str) == Some("halt")
                || self
                    .active_local_work
                    .get(&entry.id)
                    .is_some_and(|s| !s.is_empty())
            {
                return false;
            }
            let Some(&last_ns) = self.last_entry_act_mono_ns.get(&entry.id) else {
                return false;
            };
            let interval_ns = match secs.checked_mul(1_000_000_000) {
                Some(v) => v,
                None => return false,
            };
            now_mono_ns
                .checked_sub(last_ns)
                .is_some_and(|elapsed| elapsed >= interval_ns)
                && matches!(
                    self.allowances
                        .is_available(&entry.allowance_key, 1, now_mono_ns),
                    Ok(true)
                )
        })
    }

    fn clear_local_work(&mut self, attempt_id: u64) {
        if let Some(tracked) = self.attempts.get_mut(&attempt_id) {
            if tracked.local_work_active {
                tracked.local_work_active = false;
                if let Some(eid) = intent_entry_id(&tracked.act.intent) {
                    if let Some(set) = self.active_local_work.get_mut(eid) {
                        set.remove(&attempt_id);
                        if set.is_empty() {
                            self.active_local_work.remove(eid);
                        }
                    }
                }
            }
        }
    }

    /// Reset process-local ephemeral latches when a new `desk record` process run begins
    /// (`What::Began` on tape), ending dead-process local worker ownership while preserving all
    /// durable cross-run state (graph, attempts, unresolved external effects, pending cursors,
    /// governance rules, rate windows, desired scopes, and pinned wire evidence).
    pub fn on_new_run_began(&mut self) {
        self.desk_stopped = false;
        self.connected_entries.clear();
        self.subscribed_entries.clear();
        self.active_scopes.clear();
        self.started_entries.clear();
        let ended_streams = std::mem::take(&mut self.stream_to_entry);
        for (sid, _) in ended_streams {
            self.known_received.on_stream_ended(sid);
            self.known_sent.on_stream_ended(sid);
        }
        // Every OS worker thread and socket from the prior process run has terminated: clear local
        // worker activity & release local concurrency slots, while PRESERVING unresolved origin
        // effects on attempts whose bytes may have left the desk.
        let dead_local = std::mem::take(&mut self.active_local_work);
        for (_eid, aids) in dead_local {
            for aid in aids {
                if let Some(tracked) = self.attempts.get_mut(&aid) {
                    tracked.local_work_active = false;
                    let is_connection_open =
                        matches!(tracked.act.intent, ActIntent::OpenStream { .. });
                    if is_connection_open {
                        tracked.unresolved_external_effect = false;
                    }
                    let allowance_key = tracked.act.authority.allowance_key.clone();
                    if !allowance_key.is_empty() {
                        self.allowances.release_concurrent(&allowance_key, aid);
                    }
                }
            }
        }
    }

    /// Replace the active plan during recovery/replay while carrying forward open attempts,
    /// unresolved effects, stream provenance, graph state, and active subscriptions.
    pub fn replace_plan(
        &mut self,
        new_plan: CapturePlan,
        new_digest: Digest,
    ) -> Result<(), SupervisorError> {
        new_plan.validate()?;
        let mut next_allowances = AllowanceLedger::from_specs(&new_plan.allowances);
        for (key, old_state) in &self.allowances.by_key {
            if let Some(new_state) = next_allowances.by_key.get_mut(key) {
                new_state.in_flight = old_state.in_flight.clone();
                new_state.window_uses = old_state.window_uses.clone();
            }
        }
        self.plan = new_plan;
        self.plan_digest = new_digest;
        self.allowances = next_allowances;
        self.started_entries.clear();
        Ok(())
    }

    /// Override output-commit sync mode strictly for the §4/§8 negative-control witness test.
    pub fn set_sync_mode(&mut self, mode: SyncMode) {
        self.sync_mode = mode;
    }

    pub fn plan(&self) -> &CapturePlan {
        &self.plan
    }

    pub fn plan_digest(&self) -> Digest {
        self.plan_digest
    }

    pub fn graph(&self) -> &VersionedGraph {
        &self.graph
    }

    pub fn graph_mut(&mut self) -> &mut VersionedGraph {
        &mut self.graph
    }

    pub fn allowances(&self) -> &AllowanceLedger {
        &self.allowances
    }

    pub fn applied_cut(&self) -> Seq {
        self.applied_cut
    }

    pub fn advance_applied_cut(&mut self, cut: Seq) {
        if cut > self.applied_cut {
            self.applied_cut = cut;
        }
    }

    pub fn last_disk(&self) -> Option<&HostReadingStatement> {
        self.last_disk.as_ref()
    }

    pub fn last_frontier(&self) -> Option<&FrontierStatement> {
        self.last_frontier.as_ref()
    }

    pub fn attempts(&self) -> &BTreeMap<u64, TrackedAttempt> {
        &self.attempts
    }

    pub fn unresolved_attempts(&self) -> Vec<&TrackedAttempt> {
        self.attempts.values().filter(|a| a.is_open()).collect()
    }

    pub fn desk_stopped(&self) -> bool {
        self.desk_stopped
    }

    pub fn started_entries(&self) -> &BTreeSet<String> {
        &self.started_entries
    }

    pub fn pending_cursor(&self, entry_id: &str) -> Option<&str> {
        self.pending_cursors.get(entry_id).map(String::as_str)
    }

    pub fn has_pending_cursors(&self) -> bool {
        !self.pending_cursors.is_empty()
    }

    pub fn is_entry_connected(&self, entry_id: &str) -> bool {
        self.connected_entries.contains(entry_id)
    }

    pub fn is_entry_subscribed(&self, entry_id: &str) -> bool {
        self.subscribed_entries.contains(entry_id)
    }

    pub fn known_received_len(&self) -> usize {
        self.known_received.len()
    }

    pub fn known_sent_len(&self) -> usize {
        self.known_sent.len()
    }

    pub fn pinned_sent_len(&self) -> usize {
        self.known_sent.pinned_len()
    }

    pub fn is_sent_witnessed(&self, seq: Seq) -> bool {
        self.known_sent.get(&seq).is_some()
    }

    /// True when at least one streaming entry was started in this run, is currently disconnected,
    /// and has no active local worker (so a periodic timer tick should evaluate reconnect).
    pub fn has_disconnected_streaming_entry(&self) -> bool {
        if self.desk_stopped {
            return false;
        }
        self.plan.entries.iter().any(|entry| {
            matches!(
                entry.transport,
                crate::capture::plan::TransportKind::WebSocketTls
                    | crate::capture::plan::TransportKind::TwsTcp
            ) && self.started_entries.contains(&entry.id)
                && !self.connected_entries.contains(&entry.id)
                && self
                    .active_local_work
                    .get(&entry.id)
                    .is_none_or(BTreeSet::is_empty)
        })
    }

    /// True when an unstarted entry (e.g. initially blocked on shared allowance at startup) is now
    /// eligible to launch under governance and allowance.
    pub fn has_unstarted_eligible_entry(&self, now_mono_ns: u64) -> bool {
        if self.desk_stopped {
            return false;
        }
        self.plan.entries.iter().any(|entry| {
            !self.started_entries.contains(&entry.id)
                && self.governance_rules.get(&entry.id).map(String::as_str) != Some("halt")
                && self
                    .active_local_work
                    .get(&entry.id)
                    .is_none_or(BTreeSet::is_empty)
                && matches!(
                    self.allowances
                        .is_available(&entry.allowance_key, 1, now_mono_ns),
                    Ok(true)
                )
        })
    }

    /// True when a connected streaming entry has not yet subscribed and satisfies its
    /// [`crate::capture::plan::SubscriptionMode`] (`WholeChannel` vs `SubjectScoped`).
    pub fn has_pending_subscription(&self) -> bool {
        if self.desk_stopped {
            return false;
        }
        self.plan.entries.iter().any(|entry| {
            let is_streaming = matches!(
                entry.transport,
                crate::capture::plan::TransportKind::WebSocketTls
                    | crate::capture::plan::TransportKind::TwsTcp
            );
            if !is_streaming
                || !self.connected_entries.contains(&entry.id)
                || self.subscribed_entries.contains(&entry.id)
            {
                return false;
            }
            let has_subjects = self
                .desired_scopes
                .get(&entry.id)
                .is_some_and(|s| !s.is_empty())
                || !entry.initial_subjects.is_empty();
            match entry.subscription_mode {
                crate::capture::plan::SubscriptionMode::SubjectScoped => has_subjects,
                crate::capture::plan::SubscriptionMode::WholeChannel => {
                    entry.feed.is_some() || has_subjects
                }
            }
        })
    }

    /// Clear live connection/subscription latches and socket-bound local worker ownership when a
    /// streaming connection ends, advancing `applied_cut` past `ended_seq` when witnessed.
    ///
    /// Preserves `unresolved_external_effect` on any sent-but-unacknowledged subscription while
    /// freeing local worker ownership so `Trigger::Timer` can reconnect cleanly under allowance.
    pub fn mark_stream_ended(
        &mut self,
        entry_id: &str,
        stream: Option<StreamId>,
        ended_seq: Option<Seq>,
    ) {
        self.connected_entries.remove(entry_id);
        self.subscribed_entries.remove(entry_id);
        self.active_scopes.remove(entry_id);
        if let Some(sid) = stream {
            self.known_received.on_stream_ended(sid);
            self.known_sent.on_stream_ended(sid);
            self.stream_to_entry.remove(&sid);
        } else {
            let matching: Vec<StreamId> = self
                .stream_to_entry
                .iter()
                .filter_map(|(&sid, (eid, _))| (eid == entry_id).then_some(sid))
                .collect();
            for sid in matching {
                self.known_received.on_stream_ended(sid);
                self.known_sent.on_stream_ended(sid);
                self.stream_to_entry.remove(&sid);
            }
        }
        self.release_socket_local_work(entry_id);
        if let Some(seq) = ended_seq {
            self.advance_applied_cut(Seq(seq.0 + 1));
        }
    }

    /// Release local worker ownership for connection-scoped attempts on `entry_id` whose socket
    /// just ended, while keeping `unresolved_external_effect` intact for unacknowledged writes.
    fn release_socket_local_work(&mut self, entry_id: &str) {
        let candidate_aids: Vec<u64> = match self.active_local_work.get(entry_id) {
            Some(set) => set.iter().copied().collect(),
            None => Vec::new(),
        };
        for aid in candidate_aids {
            let is_socket_scoped = match self.attempts.get(&aid) {
                Some(t) => matches!(
                    t.act.intent,
                    ActIntent::OpenStream { .. }
                        | ActIntent::Subscribe { .. }
                        | ActIntent::Unsubscribe { .. }
                        | ActIntent::RotateDepthSlot { .. }
                        | ActIntent::CloseStream { .. }
                ),
                None => false,
            };
            if is_socket_scoped {
                let is_open_stream = self
                    .attempts
                    .get(&aid)
                    .is_some_and(|t| matches!(t.act.intent, ActIntent::OpenStream { .. }));
                self.clear_local_work(aid);
                if let Some(tracked) = self.attempts.get_mut(&aid) {
                    if is_open_stream {
                        tracked.unresolved_external_effect = false;
                    }
                    let allowance_key = tracked.act.authority.allowance_key.clone();
                    if !allowance_key.is_empty() {
                        self.allowances.release_concurrent(&allowance_key, aid);
                    }
                }
            }
        }
    }

    /// Apply `What::Ended` on replay/recovery, returning the affected `entry_id` if this stream
    /// mutated live connection state.
    fn mark_stream_ended_by_stream(&mut self, stream: StreamId) -> Option<String> {
        self.known_received.on_stream_ended(stream);
        self.known_sent.on_stream_ended(stream);
        if let Some((entry_id, _open_attempt_id)) = self.stream_to_entry.remove(&stream) {
            self.connected_entries.remove(&entry_id);
            self.subscribed_entries.remove(&entry_id);
            self.active_scopes.remove(&entry_id);
            self.release_socket_local_work(&entry_id);
            Some(entry_id)
        } else {
            None
        }
    }

    /// Record stream-open provenance (`origin`, `channel`) for a live transport stream so
    /// subsequent graph deltas, cursors, rotation observations, and origin discharges are checked
    /// against the authority-licensed entry.
    pub fn register_opened_stream(
        &mut self,
        stream: StreamId,
        origin: impl Into<String>,
        channel: impl Into<String>,
    ) {
        self.known_streams
            .insert(stream, (origin.into(), channel.into()));
    }

    /// Register a real `What::Sent` wire occurrence written onto the live tape by a transport
    /// worker on `stream`, advancing `applied_cut` past `seq`. Refuses record 0 (`Began`).
    pub fn register_sent_evidence(
        &mut self,
        seq: Seq,
        stream: StreamId,
    ) -> Result<(), SupervisorError> {
        if seq.0 == 0 {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "register_sent_evidence".to_owned(),
                detail: "seq 0 is Began, not a sent wire record".to_owned(),
            });
        }
        self.known_sent.insert(seq, stream);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(())
    }

    /// Register a real `What::Received` wire occurrence written onto the live tape by a transport
    /// worker on `stream`, advancing `applied_cut` past `seq`. Refuses record 0 (`Began`).
    pub fn register_received_evidence(
        &mut self,
        seq: Seq,
        stream: StreamId,
    ) -> Result<(), SupervisorError> {
        if seq.0 == 0 {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "register_received_evidence".to_owned(),
                detail: "seq 0 is Began, not a received wire record".to_owned(),
            });
        }
        self.known_received.insert(seq, stream);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(())
    }

    /// Resolve `source_seq` from the O(1) bounded in-memory cache, falling back on cache miss to
    /// an authenticated tape-segment seek (`tape::directory::Reader::from`) so evicted historical
    /// receipts never fail cold recovery or live validation.
    fn resolve_received_stream(
        &self,
        source_seq: Seq,
        tape_dir: Option<&Path>,
    ) -> Result<Option<StreamId>, SupervisorError> {
        if let Some(sid) = self.known_received.get(&source_seq) {
            return Ok(Some(sid));
        }
        let dir = match tape_dir {
            Some(d) => Some(d),
            None => self.tape_dir.as_deref(),
        };
        match dir {
            Some(d) => lookup_record_stream_on_tape(d, source_seq, false, &self.verified_cuts),
            None => Ok(None),
        }
    }

    /// Resolve `sent_seq` from the O(1) bounded in-memory cache, falling back on cache miss to
    /// an outer-checkpoint-verified tape-segment lookup.
    fn resolve_sent_stream(
        &self,
        sent_seq: Seq,
        tape_dir: Option<&Path>,
    ) -> Result<Option<StreamId>, SupervisorError> {
        if let Some(sid) = self.known_sent.get(&sent_seq) {
            return Ok(Some(sid));
        }
        let dir = match tape_dir {
            Some(d) => Some(d),
            None => self.tape_dir.as_deref(),
        };
        match dir {
            Some(d) => lookup_record_stream_on_tape(d, sent_seq, true, &self.verified_cuts),
            None => Ok(None),
        }
    }

    /// Verify that `source_seq` names a genuine `What::Received` occurrence strictly before
    /// `cut_limit` on a stream matching `entry_id`'s authorized `(origin, channel)`.
    fn verify_source_received(
        &self,
        entry_id: &str,
        source_seq: Seq,
        cut_limit: Seq,
        context: &str,
        tape_dir: Option<&Path>,
    ) -> Result<StreamId, SupervisorError> {
        if source_seq.0 == 0 {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: context.to_owned(),
                detail: "source_seq 0 is Began, not origin evidence".to_owned(),
            });
        }
        if source_seq >= cut_limit {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: context.to_owned(),
                detail: format!(
                    "source_seq {} is outside applied prefix < {}",
                    source_seq.0, cut_limit.0
                ),
            });
        }
        let Some(stream_id) = self.resolve_received_stream(source_seq, tape_dir)? else {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: context.to_owned(),
                detail: format!(
                    "source_seq {} has no received wire record in applied prefix",
                    source_seq.0
                ),
            });
        };
        let Some(entry) = self.entry_by_id(entry_id) else {
            return Err(SupervisorError::UnknownEntry(entry_id.to_owned()));
        };
        if let Some((origin, channel)) = self.known_streams.get(&stream_id) {
            if origin != &entry.origin || channel != &entry.channel {
                return Err(SupervisorError::InvalidEvidenceProvenance {
                    context: context.to_owned(),
                    detail: format!(
                        "stream {} ({origin:?}/{channel:?}) does not match entry {entry_id:?} ({:?}/{:?})",
                        stream_id.0 .0, entry.origin, entry.channel
                    ),
                });
            }
        }
        Ok(stream_id)
    }

    /// Construct verified [`ObservationEvidence`] from an actual `What::Received` wire occurrence
    /// strictly within the applied prefix, checked against `entry_id`'s authority.
    pub fn verify_observation_evidence(
        &self,
        entry_id: &str,
        slot_index: usize,
        epoch: u64,
        evidence_seq: Seq,
        subject: &str,
    ) -> Result<ObservationEvidence, SupervisorError> {
        let stream_id = self.verify_source_received(
            entry_id,
            evidence_seq,
            self.applied_cut,
            "rotation_observation",
            None,
        )?;
        Ok(ObservationEvidence::new(
            evidence_seq,
            stream_id,
            entry_id,
            slot_index,
            epoch,
            subject,
            self.applied_cut,
        )?)
    }

    /// Verify source evidence, record the observation on `rotator`, and state `capture/rotation`.
    #[allow(clippy::too_many_arguments)]
    pub fn record_rotation_observation(
        &mut self,
        receipt: &Receipt,
        rotator: &mut SlotRotator,
        slot_index: usize,
        evidence_seq: Seq,
        subject: &str,
        detail: &str,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let evidence = self.verify_observation_evidence(
            rotator.entry_id(),
            slot_index,
            rotator.epoch(),
            evidence_seq,
            subject,
        )?;
        let stmt = rotator.record_observation(&evidence, detail)?;
        self.state_rotation(receipt, &stmt, at)
    }

    /// Verify that `SettledByOrigin { ack_seq }` names a real, causally subsequent, correlated
    /// `What::Received` reply for `attempt_id`.
    fn verify_correlated_origin_reply(
        &self,
        attempt_id: u64,
        ack_seq: Seq,
        cut_limit: Seq,
        tape_dir: Option<&Path>,
    ) -> Result<(), SupervisorError> {
        let Some(tracked) = self.attempts.get(&attempt_id) else {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: format!("unknown attempt_id {attempt_id}"),
            });
        };
        if ack_seq.0 == 0 {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: "ack_seq 0 is Began, not a correlated origin reply".to_owned(),
            });
        }
        if ack_seq <= tracked.act_seq {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: format!(
                    "ack_seq {} does not follow act_seq {}",
                    ack_seq.0, tracked.act_seq.0
                ),
            });
        }
        if ack_seq >= cut_limit {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: format!(
                    "ack_seq {} is outside applied prefix < {}",
                    ack_seq.0, cut_limit.0
                ),
            });
        }
        let Some(reply_stream) = self.resolve_received_stream(ack_seq, tape_dir)? else {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: format!(
                    "ack_seq {} has no received wire record in applied prefix",
                    ack_seq.0
                ),
            });
        };
        let Some(handoff) = &tracked.handoff else {
            return Err(SupervisorError::InvalidEvidenceProvenance {
                context: "capture/outcome".to_owned(),
                detail: format!(
                    "attempt {attempt_id} has no recorded transport handoff to correlate ack_seq {}",
                    ack_seq.0
                ),
            });
        };
        match &handoff.result {
            HandoffResult::AcceptedByTransport { sent_seq } => {
                if sent_seq.0 == 0 || *sent_seq >= cut_limit {
                    return Err(SupervisorError::InvalidEvidenceProvenance {
                        context: "capture/outcome".to_owned(),
                        detail: format!(
                            "handoff sent_seq {} is outside applied prefix (0, {})",
                            sent_seq.0, cut_limit.0
                        ),
                    });
                }
                if !matches!(tracked.act.intent, ActIntent::OpenStream { .. }) {
                    if *sent_seq <= tracked.act_seq {
                        return Err(SupervisorError::InvalidEvidenceProvenance {
                            context: "capture/outcome".to_owned(),
                            detail: format!(
                                "handoff sent_seq {} does not follow act_seq {}",
                                sent_seq.0, tracked.act_seq.0
                            ),
                        });
                    }
                    let Some(sent_stream) = self.resolve_sent_stream(*sent_seq, tape_dir)? else {
                        return Err(SupervisorError::InvalidEvidenceProvenance {
                            context: "capture/outcome".to_owned(),
                            detail: format!(
                                "handoff sent_seq {} has no witnessed What::Sent wire record in applied prefix",
                                sent_seq.0
                            ),
                        });
                    };
                    if let Some(bound_stream) = handoff.stream {
                        if sent_stream != bound_stream {
                            // RFC 959 Passive FTP licenses `RETR` on the control stream while file
                            // bytes & `KIND_DATA_END` arrive on the passive data stream of the same
                            // authorized `(origin, channel)`. Single-stream transports require exact
                            // `sent_stream == bound_stream`.
                            let licensed_dual_stream = intent_entry_id(&tracked.act.intent)
                                .and_then(|eid| self.entry_by_id(eid))
                                .is_some_and(|entry| {
                                    entry.transport
                                        == crate::capture::plan::TransportKind::FtpPassive
                                        && self.known_streams.get(&sent_stream).is_some_and(
                                            |(o, c)| o == &entry.origin && c == &entry.channel,
                                        )
                                        && self.known_streams.get(&bound_stream).is_some_and(
                                            |(o, c)| o == &entry.origin && c == &entry.channel,
                                        )
                                });
                            if !licensed_dual_stream {
                                return Err(SupervisorError::InvalidEvidenceProvenance {
                                    context: "capture/outcome".to_owned(),
                                    detail: format!(
                                        "handoff sent_seq {} was sent on stream {}, expected bound stream {}",
                                        sent_seq.0, sent_stream.0 .0, bound_stream.0 .0
                                    ),
                                });
                            }
                        }
                    }
                }
                if ack_seq <= *sent_seq {
                    return Err(SupervisorError::InvalidEvidenceProvenance {
                        context: "capture/outcome".to_owned(),
                        detail: format!(
                            "ack_seq {} does not follow handoff sent_seq {}",
                            ack_seq.0, sent_seq.0
                        ),
                    });
                }
                if let Some(bound_stream) = handoff.stream {
                    if reply_stream != bound_stream {
                        return Err(SupervisorError::InvalidEvidenceProvenance {
                            context: "capture/outcome".to_owned(),
                            detail: format!(
                                "ack_seq {} arrived on stream {}, expected bound stream {}",
                                ack_seq.0, reply_stream.0 .0, bound_stream.0 .0
                            ),
                        });
                    }
                }
            }
            HandoffResult::Partial { .. } | HandoffResult::IndeterminateTransport { .. } => {
                let same_stream = handoff.stream == Some(reply_stream);
                let same_origin = match intent_entry_id(&tracked.act.intent)
                    .and_then(|eid| self.entry_by_id(eid))
                    .zip(self.known_streams.get(&reply_stream))
                {
                    Some((entry, (origin, _channel))) => origin == &entry.origin,
                    None => false,
                };
                if !same_stream && !same_origin {
                    return Err(SupervisorError::InvalidEvidenceProvenance {
                        context: "capture/outcome".to_owned(),
                        detail: format!(
                            "ack_seq {} on stream {} is not correlated with attempt {attempt_id}'s stream or origin",
                            ack_seq.0, reply_stream.0 .0
                        ),
                    });
                }
            }
            HandoffResult::RefusedLocalCapability { .. }
            | HandoffResult::FailedBeforeWire { .. } => {
                return Err(SupervisorError::InvalidEvidenceProvenance {
                    context: "capture/outcome".to_owned(),
                    detail: format!(
                        "attempt {attempt_id} never left the desk and cannot be SettledByOrigin"
                    ),
                });
            }
        }
        Ok(())
    }

    pub fn entry_by_id(&self, entry_id: &str) -> Option<&PlanEntry> {
        self.plan.entries.iter().find(|e| e.id == entry_id)
    }

    pub fn set_desired_scope(&mut self, entry_id: impl Into<String>, subjects: BTreeSet<String>) {
        self.desired_scopes.insert(entry_id.into(), subjects);
    }

    pub fn set_active_scope(&mut self, entry_id: impl Into<String>, subjects: BTreeSet<String>) {
        self.active_scopes.insert(entry_id.into(), subjects);
    }

    pub fn active_scope(&self, entry_id: &str) -> BTreeSet<String> {
        match self.active_scopes.get(entry_id) {
            Some(s) => s.clone(),
            None => BTreeSet::new(),
        }
    }

    /// Apply a signed DBSP graph batch and recompute closure for `roots`.
    pub fn integrate_graph_deltas(
        &mut self,
        cut: Seq,
        deltas: &[GraphDelta],
        roots: &BTreeSet<String>,
    ) -> Result<ClosureResult, SupervisorError> {
        self.graph.apply_batch(cut, deltas)?;
        self.advance_applied_cut(cut);
        Ok(self.graph.closure_of(roots))
    }

    /// State the plan onto `capture/plan` and sync it durably.
    pub fn state_plan(
        &mut self,
        receipt: &Receipt,
        plan_bytes: Vec<u8>,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let stmt = PlanStatement {
            plan_digest: self.plan_digest,
            plan_bytes,
        };
        let seq = receipt.state(CHANNEL_PLAN, stmt.encode(), at)?;
        if self.sync_mode == SyncMode::DurableBeforeBytes {
            receipt.sync()?;
        }
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// State a governance rule update onto `capture/governance` and update supervisor state.
    pub fn state_governance_rule(
        &mut self,
        receipt: &Receipt,
        scope_key: impl Into<String>,
        rule_body: Option<String>,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let scope_key = scope_key.into();
        let stmt = GovernanceRuleStatement {
            scope_key: scope_key.clone(),
            rule_body: rule_body.clone(),
        };
        let seq = receipt.state(CHANNEL_GOVERNANCE, stmt.encode(), at)?;
        match rule_body {
            Some(body) => {
                self.governance_rules.insert(scope_key, body);
            }
            None => {
                self.governance_rules.remove(&scope_key);
            }
        }
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// Atomically validate provenance & graph integrity, state onto `capture/graph_delta`, and
    /// integrate a signed DBSP graph transition so live supervisor state and tape replay derive
    /// the exact same versioned graph.
    ///
    /// If `source_seq` is absent/future/unlicensed or any delta overflows, `Err` is returned with
    /// ZERO tape records written and ZERO mutations to `self.graph`.
    pub fn state_graph_deltas(
        &mut self,
        receipt: &Receipt,
        source_entry_id: impl Into<String>,
        source_seq: Seq,
        deltas: &[GraphDelta],
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let source_entry_id = source_entry_id.into();
        let _ = self.verify_source_received(
            &source_entry_id,
            source_seq,
            self.applied_cut,
            "capture/graph_delta",
            None,
        )?;

        // Pre-validate atomically on touched keys with ZERO full-graph clone before committing.
        self.graph.validate_batch(deltas)?;

        let stmt = GraphDeltaStatement {
            source_entry_id,
            source_seq: Some(source_seq),
            deltas: deltas.iter().map(GraphDelta::to_encoded).collect(),
        };
        let seq = receipt.state(CHANNEL_GRAPH_DELTA, stmt.encode(), at)?;
        let next_cut = Seq(seq.0 + 1);
        self.graph.apply_batch(next_cut, deltas)?;
        self.advance_applied_cut(next_cut);
        Ok(seq)
    }

    /// State an evidenced pagination continuation cursor observed from an origin reply onto
    /// `capture/cursor`, updating `pending_cursors` for the single supervisor issuer.
    pub fn state_cursor(
        &mut self,
        receipt: &Receipt,
        entry_id: impl Into<String>,
        source_seq: Seq,
        next_target: Option<String>,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let entry_id = entry_id.into();
        let _ = self.verify_source_received(
            &entry_id,
            source_seq,
            self.applied_cut,
            "capture/cursor",
            None,
        )?;
        let stmt = CursorStatement {
            entry_id: entry_id.clone(),
            source_seq,
            next_target: next_target.clone(),
        };
        let seq = receipt.state(CHANNEL_CURSOR, stmt.encode(), at)?;
        match next_target {
            Some(target) => {
                self.pending_cursors.insert(entry_id, target);
            }
            None => {
                self.pending_cursors.remove(&entry_id);
            }
        }
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// State a host volume disk reading onto `capture/host`.
    pub fn state_host_reading(
        &mut self,
        receipt: &Receipt,
        reading: HostReadingStatement,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let seq = receipt.state(CHANNEL_HOST, reading.encode(), at)?;
        self.last_disk = Some(reading);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// State a closure frontier onto `capture/frontier`.
    pub fn state_frontier(
        &mut self,
        receipt: &Receipt,
        frontier: FrontierStatement,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let seq = receipt.state(CHANNEL_FRONTIER, frontier.encode(), at)?;
        self.last_frontier = Some(frontier);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// State a bounded-slot rotation onto `capture/rotation`.
    pub fn state_rotation(
        &mut self,
        receipt: &Receipt,
        rotation: &RotationStatement,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let seq = receipt.state(CHANNEL_ROTATION, rotation.encode(), at)?;
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// Evaluate `policy` through a [`RecordingView`] at `self.applied_cut`, then if it proposes an
    /// act, check local capability, reserve allowance, record `capture/act`, and sync durably
    /// BEFORE returning the issued act for transport handoff.
    pub fn evaluate_and_issue(
        &mut self,
        receipt: &Receipt,
        policy: &dyn AcquisitionPolicy,
        trigger: Trigger,
        clock: Stamp,
    ) -> Result<Option<IssueOutcome>, SupervisorError> {
        let cut = self.applied_cut;
        let (proposal, trace) = {
            let state_ref: &dyn StateView = self;
            let mut recording = RecordingView::new(state_ref);
            let proposal = policy.decide(&trigger, cut, clock, &mut recording);
            (proposal, recording.into_trace())
        };
        let Some(proposed) = proposal else {
            return Ok(None);
        };
        let outcome = self.issue_act(
            receipt,
            proposed.entry_id.as_deref(),
            trigger,
            clock,
            proposed.authority,
            trace,
            proposed.intent,
        )?;
        Ok(Some(outcome))
    }

    /// Issue one act directly with its recorded trace certificate:
    /// 1. Validates local capability against the entry's [`EntryAuthority`] (refusing BEFORE
    ///    transport handoff if violated, recording `HandoffResult::RefusedLocalCapability`).
    /// 2. Reserves the centralized allowance under `authority.allowance_key`.
    /// 3. Writes `capture/act` onto `receipt`.
    /// 4. Calls `receipt.sync()` (output commit: act durable on disk BEFORE bytes touch any socket).
    #[allow(clippy::too_many_arguments)]
    pub fn issue_act(
        &mut self,
        receipt: &Receipt,
        entry_id: Option<&str>,
        trigger: Trigger,
        clock_at_choice: Stamp,
        authority: IssuedAuthority,
        trace: Vec<TraceEntry>,
        intent: ActIntent,
    ) -> Result<IssueOutcome, SupervisorError> {
        let entry_auth = match entry_id {
            Some(id) => match self.entry_by_id(id) {
                Some(entry) => entry.authority.clone(),
                None => return Err(SupervisorError::UnknownEntry(id.to_owned())),
            },
            None => EntryAuthority::ReadOnly {
                account: authority.account.clone(),
            },
        };

        let attempt_id = self.next_attempt_id;
        self.next_attempt_id = self
            .next_attempt_id
            .checked_add(1)
            .expect("attempt_id fits u64");

        let act = ActStatement {
            attempt_id,
            plan_digest: self.plan_digest,
            rows_version: self.plan.rows_version.clone(),
            applied_cut: self.applied_cut,
            clock_at_choice,
            trigger,
            authority: authority.clone(),
            trace,
            intent: intent.clone(),
        };

        // Step 1: Local capability gate BEFORE any transport hand-off!
        if let Err(reason) = check_local_capability(&entry_auth, &authority, &intent) {
            let act_seq = receipt.state(CHANNEL_ACT, act.encode(), clock_at_choice)?;
            let handoff = HandoffStatement {
                attempt_id,
                stream: None,
                result: HandoffResult::RefusedLocalCapability {
                    reason: reason.clone(),
                },
            };
            let handoff_seq = receipt.state(CHANNEL_HANDOFF, handoff.encode(), clock_at_choice)?;
            if self.sync_mode == SyncMode::DurableBeforeBytes {
                receipt.sync()?;
            }
            if let Some(eid) = intent_entry_id(&act.intent) {
                self.last_entry_act_mono_ns
                    .insert(eid.to_owned(), act.clock_at_choice.monotonic_ns);
            }
            if act.trigger == Trigger::Startup {
                if let Some(eid) = intent_entry_id(&act.intent) {
                    self.started_entries.insert(eid.to_owned());
                }
            }
            if matches!(act.intent, ActIntent::StopDesk { .. }) {
                self.desk_stopped = true;
            }
            self.attempts.insert(
                attempt_id,
                TrackedAttempt {
                    act_seq,
                    act,
                    handoff: Some(handoff),
                    outcome: Some(OutcomeStatement {
                        attempt_id,
                        outcome: OutcomeKind::StoppedByDesk {
                            at_seq: handoff_seq,
                            why: format!("refused_local_capability: {reason}"),
                        },
                    }),
                    unresolved_external_effect: false,
                    local_work_active: false,
                },
            );
            self.advance_applied_cut(Seq(handoff_seq.0 + 1));
            return Ok(IssueOutcome::RefusedLocalCapability {
                attempt_id,
                act_seq,
                handoff_seq,
                reason,
            });
        }

        // Step 2: Reserve allowance centrally in the single supervisor before stating the act.
        if !authority.allowance_key.is_empty() {
            self.allowances.reserve(
                &authority.allowance_key,
                attempt_id,
                authority.allowance_cost,
                clock_at_choice.monotonic_ns,
            )?;
        }

        // Step 3: State the durable instruction onto `capture/act`.
        let act_seq = receipt.state(CHANNEL_ACT, act.encode(), clock_at_choice)?;

        // Step 4: Output commit — sync the tape BEFORE returning so bytes never leave ahead of act.
        let synced_cut = match self.sync_mode {
            SyncMode::DurableBeforeBytes => Some(receipt.sync()?),
            SyncMode::UnsyncedNegativeControl => None,
        };
        if let Some(eid) = intent_entry_id(&act.intent) {
            self.last_entry_act_mono_ns
                .insert(eid.to_owned(), act.clock_at_choice.monotonic_ns);
        }

        if act.trigger == Trigger::Startup
            || (matches!(act.trigger, Trigger::Timer { .. })
                && matches!(
                    &act.intent,
                    ActIntent::OpenStream { .. }
                        | ActIntent::NtpSync { .. }
                        | ActIntent::FetchDocument { .. }
                        | ActIntent::PagedRead { .. }
                ))
        {
            if let Some(eid) = intent_entry_id(&act.intent) {
                self.started_entries.insert(eid.to_owned());
            }
        }
        if let ActIntent::PagedRead {
            entry_id,
            cursor: Some(_),
            ..
        } = &act.intent
        {
            self.pending_cursors.remove(entry_id);
        }
        if let ActIntent::Subscribe { entry_id, .. } = &act.intent {
            self.subscribed_entries.insert(entry_id.clone());
        }
        if matches!(intent, ActIntent::StopDesk { .. }) {
            self.desk_stopped = true;
        }
        let has_external_effect = !matches!(intent, ActIntent::StopDesk { .. });
        if has_external_effect {
            if let Some(eid) = intent_entry_id(&act.intent) {
                self.active_local_work
                    .entry(eid.to_owned())
                    .or_default()
                    .insert(attempt_id);
            }
        }
        self.attempts.insert(
            attempt_id,
            TrackedAttempt {
                act_seq,
                act,
                handoff: None,
                outcome: None,
                unresolved_external_effect: has_external_effect,
                local_work_active: has_external_effect,
            },
        );
        self.advance_applied_cut(Seq(act_seq.0 + 1));

        let witness = SyncedActWitness(Box::new(SyncedActWitnessInner {
            attempt_id,
            act_seq,
            synced_cut,
            issued_at: clock_at_choice,
            authority,
            intent: intent.clone(),
        }));

        Ok(IssueOutcome::Issued {
            attempt_id,
            act_seq,
            synced_cut,
            intent,
            witness,
        })
    }

    /// Record transport hand-off evidence on `capture/handoff`.
    pub fn record_handoff(
        &mut self,
        receipt: &Receipt,
        attempt_id: u64,
        stream: Option<StreamId>,
        result: HandoffResult,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        let stmt = HandoffStatement {
            attempt_id,
            stream,
            result: result.clone(),
        };
        let seq = receipt.state(CHANNEL_HANDOFF, stmt.encode(), at)?;
        self.apply_handoff_local(stmt);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// Record outcome evidence on `capture/outcome`, verifying origin-reply correlation before
    /// discharging external effects and releasing concurrent allowance when appropriate.
    pub fn record_outcome(
        &mut self,
        receipt: &Receipt,
        attempt_id: u64,
        outcome: OutcomeKind,
        at: Stamp,
    ) -> Result<Seq, SupervisorError> {
        if let OutcomeKind::SettledByOrigin { ack_seq } = &outcome {
            self.verify_correlated_origin_reply(attempt_id, *ack_seq, self.applied_cut, None)?;
        }
        let stmt = OutcomeStatement {
            attempt_id,
            outcome,
        };
        let seq = receipt.state(CHANNEL_OUTCOME, stmt.encode(), at)?;
        self.apply_outcome_local(stmt);
        self.advance_applied_cut(Seq(seq.0 + 1));
        Ok(seq)
    }

    /// Reconstruct full supervisor state (plan, governance rules, allowances, active/pending
    /// attempts, unresolved effects, disk state, and consumed cut) from a durable tape directory
    /// after a crash or orderly restart (`2026-12-07-capture.md` §3.6, review §4).
    pub fn recover_from_tape(tape_dir: &Path) -> Result<Self, SupervisorError> {
        Self::recover_from_tape_bounded(tape_dir, None)
    }

    /// Reconstruct full supervisor state strictly from all records with `record.seq < stop_before`,
    /// bound under the active appender's writer lock to its exact committed predecessor cut.
    pub fn recover_from_tape_up_to(
        tape_dir: &Path,
        stop_before: Seq,
    ) -> Result<Self, SupervisorError> {
        Self::recover_from_tape_bounded(tape_dir, Some(stop_before))
    }

    fn recover_from_tape_bounded(
        tape_dir: &Path,
        stop_before: Option<Seq>,
    ) -> Result<Self, SupervisorError> {
        let mut reader = directory::Reader::open(tape_dir);
        let mut sup: Option<Supervisor> = None;
        let mut pending_cuts: Vec<Cut> = Vec::new();

        loop {
            match reader.next_item()? {
                Next::Record(record) => {
                    if let Some(limit) = stop_before {
                        if record.seq >= limit {
                            break;
                        }
                    }
                    let _ = apply_record_to_option(&mut sup, &record, Some(tape_dir))?;
                    if let Some(s) = sup.as_mut() {
                        for cut in pending_cuts.drain(..) {
                            s.record_verified_cut(cut);
                        }
                    }
                }
                Next::Marked { cut, .. } => {
                    if let Some(s) = sup.as_mut() {
                        s.record_verified_cut(cut);
                    } else {
                        pending_cuts.push(cut);
                    }
                }
                Next::End(end) => {
                    if let End::Closed(cut) = end {
                        if let Some(s) = sup.as_mut() {
                            s.record_verified_cut(cut);
                        }
                    }
                    break;
                }
            }
        }

        match sup {
            Some(mut s) => {
                s.set_tape_dir(tape_dir);
                Ok(s)
            }
            None => Err(SupervisorError::NoPlanOnTape),
        }
    }

    fn apply_handoff_local(&mut self, stmt: HandoffStatement) {
        let attempt_id = stmt.attempt_id;
        // ONLY pre-wire refusals/failures (where ZERO bytes could have touched any socket) may
        // clear `unresolved_external_effect`. `AcceptedByTransport`, `Partial`, and
        // `IndeterminateTransport` (socket write/flush error after bytes may have left) MUST
        // carry the unresolved external effect forward until origin evidence settles it!
        let refused_locally = matches!(stmt.result, HandoffResult::RefusedLocalCapability { .. });
        let failed_strictly_before_wire = matches!(
            stmt.result,
            HandoffResult::RefusedLocalCapability { .. } | HandoffResult::FailedBeforeWire { .. }
        );
        if let Some(tracked) = self.attempts.get_mut(&attempt_id) {
            let allowance_key = tracked.act.authority.allowance_key.clone();
            let accepted = matches!(stmt.result, HandoffResult::AcceptedByTransport { .. });
            let open_entry_id = match &tracked.act.intent {
                ActIntent::OpenStream { entry_id, .. } => Some(entry_id.clone()),
                ActIntent::Subscribe { .. }
                | ActIntent::Unsubscribe { .. }
                | ActIntent::RotateDepthSlot { .. }
                | ActIntent::PagedRead { .. }
                | ActIntent::FetchDocument { .. }
                | ActIntent::NtpSync { .. }
                | ActIntent::CloseStream { .. }
                | ActIntent::StopDesk { .. } => None,
            };
            let sub_entry_id = match &tracked.act.intent {
                ActIntent::Subscribe { entry_id, .. } => Some(entry_id.clone()),
                ActIntent::OpenStream { .. }
                | ActIntent::Unsubscribe { .. }
                | ActIntent::RotateDepthSlot { .. }
                | ActIntent::PagedRead { .. }
                | ActIntent::FetchDocument { .. }
                | ActIntent::NtpSync { .. }
                | ActIntent::CloseStream { .. }
                | ActIntent::StopDesk { .. } => None,
            };
            let pin_sent = match &stmt.result {
                HandoffResult::AcceptedByTransport { sent_seq } if open_entry_id.is_none() => {
                    Some(*sent_seq)
                }
                HandoffResult::AcceptedByTransport { .. }
                | HandoffResult::Partial { .. }
                | HandoffResult::IndeterminateTransport { .. }
                | HandoffResult::RefusedLocalCapability { .. }
                | HandoffResult::FailedBeforeWire { .. } => None,
            };
            let bound_stream = stmt.stream;
            tracked.handoff = Some(stmt);
            if let Some(sent_seq) = pin_sent {
                let _ = self.known_sent.pin_if_witnessed(sent_seq);
            }
            if accepted {
                if let Some(eid) = open_entry_id {
                    self.connected_entries.insert(eid.clone());
                    if let Some(sid) = bound_stream {
                        self.stream_to_entry.insert(sid, (eid, attempt_id));
                    }
                }
            }
            let restore_cursor = if failed_strictly_before_wire {
                match &tracked.act.intent {
                    ActIntent::PagedRead {
                        entry_id,
                        cursor: Some(target),
                        ..
                    } => Some((entry_id.clone(), target.clone())),
                    ActIntent::PagedRead { cursor: None, .. }
                    | ActIntent::OpenStream { .. }
                    | ActIntent::Subscribe { .. }
                    | ActIntent::Unsubscribe { .. }
                    | ActIntent::RotateDepthSlot { .. }
                    | ActIntent::FetchDocument { .. }
                    | ActIntent::NtpSync { .. }
                    | ActIntent::CloseStream { .. }
                    | ActIntent::StopDesk { .. } => None,
                }
            } else {
                None
            };
            if failed_strictly_before_wire {
                if let Some(eid) = sub_entry_id {
                    self.subscribed_entries.remove(&eid);
                }
                tracked.unresolved_external_effect = false;
                if !allowance_key.is_empty() {
                    if refused_locally {
                        self.allowances.refund_refused(&allowance_key, attempt_id);
                    } else {
                        self.allowances
                            .release_concurrent(&allowance_key, attempt_id);
                    }
                }
                self.clear_local_work(attempt_id);
                if let Some((eid, target)) = restore_cursor {
                    self.pending_cursors.entry(eid).or_insert(target);
                }
            }
        }
    }

    fn apply_outcome_local(&mut self, stmt: OutcomeStatement) {
        let attempt_id = stmt.attempt_id;
        let (release_concurrent, clears_external) = match &stmt.outcome {
            OutcomeKind::ConnectFailed(_) => (true, true),
            OutcomeKind::SettledByOrigin { .. } => (true, true),
            // Per §3.1 & review §2: local timeout or desk stop after handoff ends the local wait
            // and frees local slot concurrency, yet carries unresolved external effect until
            // origin evidence settles it!
            OutcomeKind::TimedOut { .. } | OutcomeKind::StoppedByDesk { .. } => (true, false),
            OutcomeKind::StillOpen => (false, false),
        };
        if let Some(tracked) = self.attempts.get_mut(&attempt_id) {
            let allowance_key = tracked.act.authority.allowance_key.clone();
            let handoff_never_left = match &tracked.handoff {
                Some(h) => matches!(
                    h.result,
                    HandoffResult::RefusedLocalCapability { .. }
                        | HandoffResult::FailedBeforeWire { .. }
                ),
                None => false,
            };
            let handoff_indeterminate_or_sent = match &tracked.handoff {
                Some(h) => matches!(
                    h.result,
                    HandoffResult::AcceptedByTransport { .. }
                        | HandoffResult::Partial { .. }
                        | HandoffResult::IndeterminateTransport { .. }
                ),
                None => false,
            };
            let settled_by_origin = matches!(stmt.outcome, OutcomeKind::SettledByOrigin { .. });
            let settled_sub = if settled_by_origin {
                match &tracked.act.intent {
                    ActIntent::Subscribe { entry_id, subjects } => {
                        Some((entry_id.clone(), subjects.clone()))
                    }
                    ActIntent::OpenStream { .. }
                    | ActIntent::Unsubscribe { .. }
                    | ActIntent::RotateDepthSlot { .. }
                    | ActIntent::PagedRead { .. }
                    | ActIntent::FetchDocument { .. }
                    | ActIntent::NtpSync { .. }
                    | ActIntent::CloseStream { .. }
                    | ActIntent::StopDesk { .. } => None,
                }
            } else {
                None
            };
            let unpin_sent = match &tracked.handoff {
                Some(h) => match h.result {
                    HandoffResult::AcceptedByTransport { sent_seq } => Some(sent_seq),
                    HandoffResult::Partial { .. }
                    | HandoffResult::IndeterminateTransport { .. }
                    | HandoffResult::RefusedLocalCapability { .. }
                    | HandoffResult::FailedBeforeWire { .. } => None,
                },
                None => None,
            };
            let restore_cursor_on_connect_fail =
                if matches!(stmt.outcome, OutcomeKind::ConnectFailed(_)) {
                    match &tracked.act.intent {
                        ActIntent::PagedRead {
                            entry_id,
                            cursor: Some(target),
                            ..
                        } => Some((entry_id.clone(), target.clone())),
                        ActIntent::PagedRead { cursor: None, .. }
                        | ActIntent::OpenStream { .. }
                        | ActIntent::Subscribe { .. }
                        | ActIntent::Unsubscribe { .. }
                        | ActIntent::RotateDepthSlot { .. }
                        | ActIntent::FetchDocument { .. }
                        | ActIntent::NtpSync { .. }
                        | ActIntent::CloseStream { .. }
                        | ActIntent::StopDesk { .. } => None,
                    }
                } else {
                    None
                };
            tracked.outcome = Some(stmt);
            if settled_by_origin
                || handoff_never_left
                || (clears_external && !handoff_indeterminate_or_sent)
            {
                tracked.unresolved_external_effect = false;
                if let Some(sent_seq) = unpin_sent {
                    self.known_sent.unpin(sent_seq);
                }
            }
            if let Some((eid, subjects)) = settled_sub {
                let entry_active = self.active_scopes.entry(eid).or_default();
                for s in subjects {
                    entry_active.insert(s);
                }
            }
            if release_concurrent {
                self.clear_local_work(attempt_id);
                if !allowance_key.is_empty() {
                    self.allowances
                        .release_concurrent(&allowance_key, attempt_id);
                }
            }
            if let Some((eid, target)) = restore_cursor_on_connect_fail {
                self.pending_cursors.entry(eid).or_insert(target);
            }
        }
    }
}

impl StateView for Supervisor {
    fn query_state(&self, accessor: &str, argument: &str) -> TraceReply {
        match accessor {
            "plan_digest" => TraceReply::Digest(self.plan_digest),
            "rows_version" => TraceReply::Text(self.plan.rows_version.clone()),
            "governance_rule" => match self.governance_rules.get(argument) {
                Some(rule) => TraceReply::Text(rule.clone()),
                None => TraceReply::Empty,
            },
            "graph_has_node" => TraceReply::Bool(self.graph.has_node(argument)),
            "desired_scope" => match self.desired_scopes.get(argument) {
                Some(set) => TraceReply::List(set.iter().cloned().collect()),
                None => TraceReply::Empty,
            },
            "active_scope" => match self.active_scopes.get(argument) {
                Some(set) => TraceReply::List(set.iter().cloned().collect()),
                None => TraceReply::Empty,
            },
            "disk_decision" => match &self.last_disk {
                Some(d) => match d.decision {
                    HostDiskDecision::Continue => TraceReply::Text("continue".to_owned()),
                    HostDiskDecision::StopNearFloor => {
                        TraceReply::Text("stop_near_floor".to_owned())
                    }
                },
                None => TraceReply::Empty,
            },
            "pending_attempts" => {
                let count = self
                    .attempts
                    .values()
                    .filter(|a| {
                        a.is_open()
                            && (argument.is_empty()
                                || intent_entry_id(&a.act.intent) == Some(argument))
                    })
                    .count();
                TraceReply::Count(u64::try_from(count).expect("count fits u64"))
            }
            "pending_local_work" => {
                let count = if argument.is_empty() {
                    self.active_local_work.values().map(BTreeSet::len).sum()
                } else {
                    match self.active_local_work.get(argument) {
                        Some(set) => set.len(),
                        None => 0,
                    }
                };
                TraceReply::Count(u64::try_from(count).expect("count fits u64"))
            }
            "allowance_in_flight" => TraceReply::Count(self.allowances.in_flight_count(argument)),
            "desk_stopped" => TraceReply::Bool(self.desk_stopped),
            "entry_started" => TraceReply::Bool(self.started_entries.contains(argument)),
            "entry_connected" => TraceReply::Bool(self.connected_entries.contains(argument)),
            "entry_subscribed" => TraceReply::Bool(self.subscribed_entries.contains(argument)),
            "pending_cursor" => match self.pending_cursors.get(argument) {
                Some(target) => TraceReply::Text(target.clone()),
                None => TraceReply::Empty,
            },
            "last_entry_act_mono_ns" => match self.last_entry_act_mono_ns.get(argument) {
                Some(&ns) => TraceReply::Count(ns),
                None => TraceReply::Empty,
            },
            "allowance_available" => {
                let Some((key_and_cost, mono_str)) = argument.rsplit_once(':') else {
                    return TraceReply::Bool(false);
                };
                let Some((key, cost_str)) = key_and_cost.rsplit_once(':') else {
                    return TraceReply::Bool(false);
                };
                let (Ok(cost), Ok(now_mono_ns)) =
                    (cost_str.parse::<u64>(), mono_str.parse::<u64>())
                else {
                    return TraceReply::Bool(false);
                };
                if key.is_empty() {
                    return TraceReply::Bool(true);
                }
                match self.allowances.is_available(key, cost, now_mono_ns) {
                    Ok(avail) => TraceReply::Bool(avail),
                    Err(_) => TraceReply::Bool(false),
                }
            }
            _ => TraceReply::Empty,
        }
    }
}

fn intent_entry_id(intent: &ActIntent) -> Option<&str> {
    match intent {
        ActIntent::OpenStream { entry_id, .. }
        | ActIntent::Subscribe { entry_id, .. }
        | ActIntent::Unsubscribe { entry_id, .. }
        | ActIntent::RotateDepthSlot { entry_id, .. }
        | ActIntent::PagedRead { entry_id, .. }
        | ActIntent::FetchDocument { entry_id, .. }
        | ActIntent::NtpSync { entry_id, .. }
        | ActIntent::CloseStream { entry_id, .. } => Some(entry_id.as_str()),
        ActIntent::StopDesk { .. } => None,
    }
}

/// Outer-checkpoint-verified tape-segment lookup used strictly on [`BoundedSeqIndex`] cache miss
/// (>65,536 intervening records).
///
/// `tape::directory::Reader::from(tape_dir, target_seq)` starts from the segment holding
/// `target_seq` and takes a nonzero segment's header restatement as given. To bind that seek back
/// to the outer reader's full `Seq(0)` hash chain, we continue reading strictly to the first mark
/// (`Next::Marked` or `Next::End(End::Closed)`) with `cut.next > target_seq` and verify its digest
/// matches `verified_cuts` (whenever the outer chain has recorded a verified mark past `target_seq`).
fn lookup_record_stream_on_tape(
    tape_dir: &Path,
    target_seq: Seq,
    want_sent: bool,
    verified_cuts: &BTreeMap<Seq, Digest>,
) -> Result<Option<StreamId>, SupervisorError> {
    let has_outer_checkpoint = verified_cuts
        .range((Bound::Included(Seq(target_seq.0 + 1)), Bound::Unbounded))
        .next()
        .is_some();
    let mut reader = directory::Reader::from(tape_dir, target_seq);
    let mut found: Option<Option<StreamId>> = None;
    loop {
        match reader.next_item()? {
            Next::Record(rec) => {
                if rec.seq < target_seq {
                    continue;
                }
                if rec.seq == target_seq {
                    let sid = match (&rec.what, want_sent) {
                        (What::Sent { stream, .. }, true) => Some(*stream),
                        (What::Received { stream, .. }, false) => Some(*stream),
                        (
                            What::Began(_)
                            | What::Stopped { .. }
                            | What::Opened(_)
                            | What::Received { .. }
                            | What::Sent { .. }
                            | What::Ended { .. }
                            | What::Stated { .. },
                            _,
                        ) => None,
                    };
                    if !has_outer_checkpoint {
                        return Ok(sid);
                    }
                    found = Some(sid);
                } else if !has_outer_checkpoint {
                    return Ok(None);
                }
            }
            Next::Marked { cut, .. } => {
                if cut.next > target_seq {
                    if let Some(&expected) = verified_cuts.get(&cut.next) {
                        if cut.digest != expected {
                            return Err(SupervisorError::InvalidEvidenceProvenance {
                                context: "cold_cache_miss_lookup".to_owned(),
                                detail: format!(
                                    "segment checkpoint digest mismatch at cut {} for target_seq {}",
                                    cut.next.0, target_seq.0
                                ),
                            });
                        }
                        if let Some(res) = found {
                            return Ok(res);
                        }
                        return Ok(None);
                    }
                }
            }
            Next::End(end) => {
                if let End::Closed(cut) = end {
                    if cut.next > target_seq {
                        if let Some(&expected) = verified_cuts.get(&cut.next) {
                            if cut.digest != expected {
                                return Err(SupervisorError::InvalidEvidenceProvenance {
                                    context: "cold_cache_miss_lookup".to_owned(),
                                    detail: format!(
                                        "closed segment checkpoint digest mismatch at cut {} for target_seq {}",
                                        cut.next.0, target_seq.0
                                    ),
                                });
                            }
                            return Ok(found.flatten());
                        }
                    }
                }
                if has_outer_checkpoint {
                    return Err(SupervisorError::InvalidEvidenceProvenance {
                        context: "cold_cache_miss_lookup".to_owned(),
                        detail: format!(
                            "cold lookup for seq {} failed to meet any outer-verified checkpoint",
                            target_seq.0
                        ),
                    });
                }
                return Ok(found.flatten());
            }
        }
    }
}

fn apply_record_to_option(
    sup_slot: &mut Option<Supervisor>,
    record: &Record,
    tape_dir: Option<&Path>,
) -> Result<Option<String>, SupervisorError> {
    let mut ended_entry: Option<String> = None;
    let next_cut = Seq(record.seq.0 + 1);
    match &record.what {
        What::Stated { channel, bytes, .. } => match channel.as_str() {
            CHANNEL_PLAN => {
                let stmt = PlanStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                let (plan, computed_digest) = CapturePlan::parse_json(&stmt.plan_bytes)?;
                if computed_digest != stmt.plan_digest {
                    return Err(SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: "plan_digest mismatch against plan_bytes".to_owned(),
                    });
                }
                match sup_slot.as_mut() {
                    Some(existing) => {
                        existing.replace_plan(plan, stmt.plan_digest)?;
                        existing.advance_applied_cut(next_cut);
                    }
                    None => {
                        let mut sup = Supervisor::new(plan, stmt.plan_digest)?;
                        sup.advance_applied_cut(next_cut);
                        *sup_slot = Some(sup);
                    }
                }
            }
            CHANNEL_ACT => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let act = ActStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                if act.attempt_id >= sup.next_attempt_id {
                    sup.next_attempt_id = act.attempt_id + 1;
                }
                if let Some(eid) = intent_entry_id(&act.intent) {
                    sup.last_entry_act_mono_ns
                        .insert(eid.to_owned(), act.clock_at_choice.monotonic_ns);
                }
                if !act.authority.allowance_key.is_empty() {
                    let _ = sup.allowances.reserve(
                        &act.authority.allowance_key,
                        act.attempt_id,
                        act.authority.allowance_cost,
                        act.clock_at_choice.monotonic_ns,
                    );
                }
                let has_external_effect = !matches!(act.intent, ActIntent::StopDesk { .. });
                if act.trigger == Trigger::Startup
                    || (matches!(act.trigger, Trigger::Timer { .. })
                        && matches!(
                            &act.intent,
                            ActIntent::OpenStream { .. }
                                | ActIntent::NtpSync { .. }
                                | ActIntent::FetchDocument { .. }
                                | ActIntent::PagedRead { .. }
                        ))
                {
                    if let Some(eid) = intent_entry_id(&act.intent) {
                        sup.started_entries.insert(eid.to_owned());
                    }
                }
                if let ActIntent::PagedRead {
                    entry_id,
                    cursor: Some(_),
                    ..
                } = &act.intent
                {
                    sup.pending_cursors.remove(entry_id);
                }
                if let ActIntent::Subscribe { entry_id, .. } = &act.intent {
                    sup.subscribed_entries.insert(entry_id.clone());
                }
                if matches!(act.intent, ActIntent::StopDesk { .. }) {
                    sup.desk_stopped = true;
                }
                if has_external_effect {
                    if let Some(eid) = intent_entry_id(&act.intent) {
                        sup.active_local_work
                            .entry(eid.to_owned())
                            .or_default()
                            .insert(act.attempt_id);
                    }
                }
                sup.attempts.insert(
                    act.attempt_id,
                    TrackedAttempt {
                        act_seq: record.seq,
                        act,
                        handoff: None,
                        outcome: None,
                        unresolved_external_effect: has_external_effect,
                        local_work_active: has_external_effect,
                    },
                );
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_HANDOFF => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = HandoffStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                sup.apply_handoff_local(stmt);
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_OUTCOME => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = OutcomeStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                if let OutcomeKind::SettledByOrigin { ack_seq } = stmt.outcome {
                    sup.verify_correlated_origin_reply(
                        stmt.attempt_id,
                        ack_seq,
                        record.seq,
                        tape_dir,
                    )?;
                }
                sup.apply_outcome_local(stmt);
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_HOST => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = HostReadingStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                sup.last_disk = Some(stmt);
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_FRONTIER => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = FrontierStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                sup.last_frontier = Some(stmt);
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_GOVERNANCE => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = GovernanceRuleStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                match stmt.rule_body {
                    Some(body) => {
                        sup.governance_rules.insert(stmt.scope_key, body);
                    }
                    None => {
                        sup.governance_rules.remove(&stmt.scope_key);
                    }
                }
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_GRAPH_DELTA => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = GraphDeltaStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                let Some(src_seq) = stmt.source_seq else {
                    return Err(SupervisorError::InvalidEvidenceProvenance {
                        context: "capture/graph_delta".to_owned(),
                        detail: format!("graph delta at seq {} has no source_seq", record.seq.0),
                    });
                };
                let _ = sup.verify_source_received(
                    &stmt.source_entry_id,
                    src_seq,
                    record.seq,
                    "capture/graph_delta",
                    tape_dir,
                )?;
                let deltas: Vec<GraphDelta> =
                    stmt.deltas.iter().map(GraphDelta::from_encoded).collect();
                sup.graph.apply_batch(next_cut, &deltas)?;
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_CURSOR => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = CursorStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                let _ = sup.verify_source_received(
                    &stmt.entry_id,
                    stmt.source_seq,
                    record.seq,
                    "capture/cursor",
                    tape_dir,
                )?;
                match stmt.next_target {
                    Some(target) => {
                        sup.pending_cursors.insert(stmt.entry_id, target);
                    }
                    None => {
                        sup.pending_cursors.remove(&stmt.entry_id);
                    }
                }
                sup.advance_applied_cut(next_cut);
            }
            CHANNEL_ROTATION => {
                let Some(sup) = sup_slot.as_mut() else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let stmt = RotationStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                if let Some(ev_seq) = stmt.evidence_seq {
                    let _ = sup.verify_source_received(
                        &stmt.entry_id,
                        ev_seq,
                        record.seq,
                        "capture/rotation",
                        tape_dir,
                    )?;
                }
                sup.advance_applied_cut(next_cut);
            }
            _ => {
                if let Some(sup) = sup_slot.as_mut() {
                    sup.advance_applied_cut(next_cut);
                }
            }
        },
        What::Opened(opened) => {
            if let Some(sup) = sup_slot.as_mut() {
                sup.known_streams.insert(
                    StreamId(record.seq),
                    (opened.origin.clone(), opened.channel.clone()),
                );
                sup.advance_applied_cut(next_cut);
            }
        }
        What::Received { stream, .. } => {
            if let Some(sup) = sup_slot.as_mut() {
                sup.known_received.insert(record.seq, *stream);
                sup.advance_applied_cut(next_cut);
            }
        }
        What::Sent { stream, .. } => {
            if let Some(sup) = sup_slot.as_mut() {
                sup.known_sent.insert(record.seq, *stream);
                sup.advance_applied_cut(next_cut);
            }
        }
        What::Ended { stream, .. } => {
            if let Some(sup) = sup_slot.as_mut() {
                ended_entry = sup.mark_stream_ended_by_stream(*stream);
                sup.advance_applied_cut(next_cut);
            }
        }
        What::Began(_) => {
            if let Some(sup) = sup_slot.as_mut() {
                sup.on_new_run_began();
                sup.advance_applied_cut(next_cut);
            }
        }
        What::Stopped { .. } => {
            if let Some(sup) = sup_slot.as_mut() {
                sup.advance_applied_cut(next_cut);
            }
        }
    }
    Ok(ended_entry)
}

// --- Read-Trace Replay Verifier & Governance Cache-Invalidation Check (§4, review §8) ------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceValidity {
    /// Every entry in the recorded trace (empty reads included) still yields the identical reply.
    StillValid,
    /// At least one recorded entry's reply changed under the state at the new cut!
    Invalidated {
        entry_index: usize,
        accessor: String,
        argument: String,
        recorded_reply: TraceReply,
        reply_now: TraceReply,
    },
}

/// Check whether every recorded read-trace entry (including [`TraceReply::Empty`]) agrees with
/// `state` (`readTraceCertificateSound` & `emptyGovernanceReadDetectsNewRule`).
pub fn check_trace_against_state(trace: &[TraceEntry], state: &dyn StateView) -> TraceValidity {
    for (idx, entry) in trace.iter().enumerate() {
        let now = state.query_state(&entry.accessor, &entry.argument);
        if now != entry.reply {
            return TraceValidity::Invalidated {
                entry_index: idx,
                accessor: entry.accessor.clone(),
                argument: entry.argument.clone(),
                recorded_reply: entry.reply.clone(),
                reply_now: now,
            };
        }
    }
    TraceValidity::StillValid
}

/// One replay mismatch discovered by [`replay_verify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayMismatch {
    /// Recorded act's `applied_cut` exceeded the act's own sequence number.
    FutureAppliedCut {
        act_seq: Seq,
        attempt_id: u64,
        applied_cut: Seq,
    },
    /// Recorded act's `applied_cut` predates an already-applied supervisor state transition
    /// (preventing surplus issuance from a stale pre-stop or pre-consumption cut).
    StaleAppliedCut {
        act_seq: Seq,
        attempt_id: u64,
        applied_cut: Seq,
        minimum_cut: Seq,
    },
    /// Recorded act's `plan_digest` or `rows_version` did not match the active plan at that cut.
    PlanMismatch {
        act_seq: Seq,
        attempt_id: u64,
        recorded_plan: Digest,
        active_plan: Digest,
    },
    /// Recorded act violated the centralized allowance ledger and was not refused locally.
    AllowanceViolation {
        act_seq: Seq,
        attempt_id: u64,
        reason: String,
    },
    /// Replay returned `None` when the tape recorded an act.
    MissingDecision { act_seq: Seq, attempt_id: u64 },
    /// Replayed read trace differed from the recorded trace (e.g. a dropped empty read).
    TraceDiff {
        act_seq: Seq,
        attempt_id: u64,
        recorded: Vec<TraceEntry>,
        replayed: Vec<TraceEntry>,
    },
    /// Replayed intent differed from the recorded intent.
    IntentDiff {
        act_seq: Seq,
        attempt_id: u64,
        recorded: ActIntent,
        replayed: ActIntent,
    },
    /// Replayed authority differed from the recorded authority.
    AuthorityDiff {
        act_seq: Seq,
        attempt_id: u64,
        recorded: IssuedAuthority,
        replayed: IssuedAuthority,
    },
    /// An evidenced trigger on the tape required an act under the policy at `expected_at_cut`,
    /// yet no matching `capture/act` was recorded on the tape!
    MissingRequiredAct {
        trigger: Trigger,
        expected_at_cut: Seq,
        expected_intent: ActIntent,
        expected_trace: Vec<TraceEntry>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayReport {
    pub records_read: u64,
    pub acts_checked: u64,
    pub required_triggers_checked: u64,
    pub mismatches: Vec<ReplayMismatch>,
}

struct PendingTriggerObligation {
    trigger: Trigger,
    expected_at_cut: Seq,
    proposed: ProposedAct,
    expected_trace: Vec<TraceEntry>,
}

/// Replay the entire tape in `tape_dir` in a single streaming `O(N)` pass using a fixed `policy`.
pub fn replay_verify(
    tape_dir: &Path,
    policy: &dyn AcquisitionPolicy,
) -> Result<ReplayReport, SupervisorError> {
    replay_verify_streaming(tape_dir, Some(policy), None)
}

/// Policy constructor invoked dynamically on each `capture/plan` statement during streaming replay.
pub type PolicyFactory<'a> = &'a dyn Fn(&CapturePlan) -> Box<dyn AcquisitionPolicy>;

/// Replay the entire tape in `tape_dir` in a single streaming `O(N)` pass, constructing the active
/// [`AcquisitionPolicy`] dynamically from each `capture/plan` statement as plan revisions occur.
pub fn replay_verify_with_policy_factory(
    tape_dir: &Path,
    factory: PolicyFactory<'_>,
) -> Result<ReplayReport, SupervisorError> {
    replay_verify_streaming(tape_dir, None, Some(factory))
}

fn replay_verify_streaming(
    tape_dir: &Path,
    fixed_policy: Option<&dyn AcquisitionPolicy>,
    policy_factory: Option<PolicyFactory<'_>>,
) -> Result<ReplayReport, SupervisorError> {
    let mut reader = directory::Reader::open(tape_dir);
    let mut records_read = 0u64;
    let mut acts_checked = 0u64;
    let mut required_triggers_checked = 0u64;
    let mut mismatches = Vec::new();
    let mut state_at_prefix: Option<Supervisor> = None;
    let mut dynamic_policy: Option<Box<dyn AcquisitionPolicy>> = None;
    let mut last_supervisor_cut = Seq(0);
    let mut ended_cut_by_entry: BTreeMap<String, Seq> = BTreeMap::new();
    let mut last_stamp = Stamp {
        wall_ns: 0,
        monotonic_ns: 0,
    };
    let mut startup_checked_for_plan = false;
    let mut pending_disk_trigger: Option<PendingTriggerObligation> = None;
    let mut pending_cursor_triggers: BTreeMap<String, PendingTriggerObligation> = BTreeMap::new();
    let mut pending_connect_triggers: BTreeMap<String, PendingTriggerObligation> = BTreeMap::new();
    let mut pending_allowance_check: Option<(u64, ReplayMismatch)> = None;

    let flush_pending_triggers = |disk: &mut Option<PendingTriggerObligation>,
                                  cursors: &mut BTreeMap<String, PendingTriggerObligation>,
                                  connects: &mut BTreeMap<String, PendingTriggerObligation>,
                                  out: &mut Vec<ReplayMismatch>| {
        if let Some(p) = disk.take() {
            out.push(ReplayMismatch::MissingRequiredAct {
                trigger: p.trigger,
                expected_at_cut: p.expected_at_cut,
                expected_intent: p.proposed.intent,
                expected_trace: p.expected_trace,
            });
        }
        for (_, p) in std::mem::take(cursors) {
            out.push(ReplayMismatch::MissingRequiredAct {
                trigger: p.trigger,
                expected_at_cut: p.expected_at_cut,
                expected_intent: p.proposed.intent,
                expected_trace: p.expected_trace,
            });
        }
        for (_, p) in std::mem::take(connects) {
            out.push(ReplayMismatch::MissingRequiredAct {
                trigger: p.trigger,
                expected_at_cut: p.expected_at_cut,
                expected_intent: p.proposed.intent,
                expected_trace: p.expected_trace,
            });
        }
    };

    let mut pending_cuts_replay: Vec<Cut> = Vec::new();
    loop {
        let record = match reader.next_item()? {
            Next::Record(rec) => rec,
            Next::Marked { cut, .. } => {
                if let Some(sup) = state_at_prefix.as_mut() {
                    sup.record_verified_cut(cut);
                } else {
                    pending_cuts_replay.push(cut);
                }
                continue;
            }
            Next::End(_) => break,
        };
        if let Some(sup) = state_at_prefix.as_mut() {
            for cut in pending_cuts_replay.drain(..) {
                sup.record_verified_cut(cut);
            }
        }
        records_read += 1;
        last_stamp = record.at;

        // If a previous act failed allowance check and this record is NOT its local refusal
        // handoff, flush the AllowanceViolation immediately!
        if let Some((pending_aid, mismatch)) = pending_allowance_check.take() {
            let is_local_refusal = match &record.what {
                What::Stated { channel, bytes, .. } if channel == CHANNEL_HANDOFF => {
                    match HandoffStatement::decode(bytes) {
                        Ok(h) => {
                            h.attempt_id == pending_aid
                                && matches!(h.result, HandoffResult::RefusedLocalCapability { .. })
                        }
                        Err(_) => false,
                    }
                }
                What::Began(_)
                | What::Stopped { .. }
                | What::Opened(_)
                | What::Received { .. }
                | What::Sent { .. }
                | What::Ended { .. }
                | What::Stated { .. } => false,
            };
            if !is_local_refusal {
                mismatches.push(mismatch);
            }
        }

        // When a subsequent process run begins (`What::Began` after an earlier plan), finalize
        // pending obligations of the ending run before `apply_record_to_option` resets ephemeral
        // per-run latches via `on_new_run_began()`.
        if matches!(&record.what, What::Began(_)) && state_at_prefix.is_some() {
            let active_policy: Option<&dyn AcquisitionPolicy> = match fixed_policy {
                Some(p) => Some(p),
                None => dynamic_policy.as_deref(),
            };
            flush_pending_triggers(
                &mut pending_disk_trigger,
                &mut pending_cursor_triggers,
                &mut pending_connect_triggers,
                &mut mismatches,
            );
            if !startup_checked_for_plan {
                if let (Some(prev_sup), Some(pol)) = (&state_at_prefix, active_policy) {
                    check_missing_startup_acts(
                        prev_sup,
                        record.seq,
                        record.at,
                        pol,
                        &mut required_triggers_checked,
                        &mut mismatches,
                    );
                }
                startup_checked_for_plan = true;
            }
            ended_cut_by_entry.clear();
        }

        // Pre-record checks against active plan & policy.
        if let What::Stated { channel, bytes, .. } = &record.what {
            let active_policy: Option<&dyn AcquisitionPolicy> = match fixed_policy {
                Some(p) => Some(p),
                None => dynamic_policy.as_deref(),
            };

            if channel == CHANNEL_PLAN {
                flush_pending_triggers(
                    &mut pending_disk_trigger,
                    &mut pending_cursor_triggers,
                    &mut pending_connect_triggers,
                    &mut mismatches,
                );
                if !startup_checked_for_plan {
                    if let (Some(prev_sup), Some(pol)) = (&state_at_prefix, active_policy) {
                        check_missing_startup_acts(
                            prev_sup,
                            record.seq,
                            record.at,
                            pol,
                            &mut required_triggers_checked,
                            &mut mismatches,
                        );
                    }
                }
                startup_checked_for_plan = false;
            } else if channel == CHANNEL_HOST {
                // Any unfulfilled DiskCheck obligation from an earlier capture/host reading is now missed!
                if let Some(prev) = pending_disk_trigger.take() {
                    mismatches.push(ReplayMismatch::MissingRequiredAct {
                        trigger: prev.trigger,
                        expected_at_cut: prev.expected_at_cut,
                        expected_intent: prev.proposed.intent,
                        expected_trace: prev.expected_trace,
                    });
                }
                if !startup_checked_for_plan {
                    if let Ok(host_stmt) = HostReadingStatement::decode(bytes) {
                        if host_stmt.decision == HostDiskDecision::StopNearFloor {
                            if let (Some(prev_sup), Some(pol)) = (&state_at_prefix, active_policy) {
                                if !prev_sup.started_entries().is_empty() {
                                    check_missing_startup_acts(
                                        prev_sup,
                                        record.seq,
                                        record.at,
                                        pol,
                                        &mut required_triggers_checked,
                                        &mut mismatches,
                                    );
                                    startup_checked_for_plan = true;
                                }
                            }
                        }
                    }
                }
            } else if channel == CHANNEL_CURSOR {
                if let Ok(cursor_stmt) = CursorStatement::decode(bytes) {
                    if let Some(prev) = pending_cursor_triggers.remove(&cursor_stmt.entry_id) {
                        mismatches.push(ReplayMismatch::MissingRequiredAct {
                            trigger: prev.trigger,
                            expected_at_cut: prev.expected_at_cut,
                            expected_intent: prev.proposed.intent,
                            expected_trace: prev.expected_trace,
                        });
                    }
                }
            } else if channel == CHANNEL_ACT {
                acts_checked += 1;
                let act = ActStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;

                let Some(view_sup) = &state_at_prefix else {
                    return Err(SupervisorError::NoPlanOnTape);
                };
                let Some(pol) = active_policy else {
                    return Err(SupervisorError::NoPlanOnTape);
                };

                if matches!(act.intent, ActIntent::StopDesk { .. }) && !startup_checked_for_plan {
                    check_missing_startup_acts(
                        view_sup,
                        record.seq,
                        record.at,
                        pol,
                        &mut required_triggers_checked,
                        &mut mismatches,
                    );
                    startup_checked_for_plan = true;
                }

                // 1. Cut, plan, allowance, and exact single-pass policy decision checks.
                // Any entry whose live connection state was mutated by `What::Ended` at `ended_cut`
                // cannot be read by an act claiming `applied_cut < ended_cut`!
                let mut required_entry_cut = last_supervisor_cut;
                for te in &act.trace {
                    if matches!(
                        te.accessor.as_str(),
                        "entry_connected"
                            | "entry_subscribed"
                            | "active_scope"
                            | "pending_local_work"
                            | "pending_attempts"
                    ) {
                        if let Some(&ended_cut) = ended_cut_by_entry.get(&te.argument) {
                            if ended_cut > required_entry_cut {
                                required_entry_cut = ended_cut;
                            }
                        }
                    }
                }
                if act.applied_cut > record.seq {
                    mismatches.push(ReplayMismatch::FutureAppliedCut {
                        act_seq: record.seq,
                        attempt_id: act.attempt_id,
                        applied_cut: act.applied_cut,
                    });
                } else if act.applied_cut < required_entry_cut {
                    mismatches.push(ReplayMismatch::StaleAppliedCut {
                        act_seq: record.seq,
                        attempt_id: act.attempt_id,
                        applied_cut: act.applied_cut,
                        minimum_cut: required_entry_cut,
                    });
                } else {
                    if act.plan_digest != view_sup.plan_digest()
                        || act.rows_version != view_sup.plan().rows_version
                    {
                        mismatches.push(ReplayMismatch::PlanMismatch {
                            act_seq: record.seq,
                            attempt_id: act.attempt_id,
                            recorded_plan: act.plan_digest,
                            active_plan: view_sup.plan_digest(),
                        });
                    }
                    if !act.authority.allowance_key.is_empty() {
                        match view_sup.allowances().is_available(
                            &act.authority.allowance_key,
                            act.authority.allowance_cost,
                            act.clock_at_choice.monotonic_ns,
                        ) {
                            Ok(true) => {}
                            Ok(false) => {
                                pending_allowance_check = Some((
                                    act.attempt_id,
                                    ReplayMismatch::AllowanceViolation {
                                        act_seq: record.seq,
                                        attempt_id: act.attempt_id,
                                        reason: format!(
                                            "allowance {:?} exhausted at monotonic_ns {}",
                                            act.authority.allowance_key,
                                            act.clock_at_choice.monotonic_ns
                                        ),
                                    },
                                ));
                            }
                            Err(err) => {
                                pending_allowance_check = Some((
                                    act.attempt_id,
                                    ReplayMismatch::AllowanceViolation {
                                        act_seq: record.seq,
                                        attempt_id: act.attempt_id,
                                        reason: err.to_string(),
                                    },
                                ));
                            }
                        }
                    }

                    let state_ref: &dyn StateView = view_sup;
                    let mut recording = RecordingView::new(state_ref);
                    let decision = pol.decide(
                        &act.trigger,
                        act.applied_cut,
                        act.clock_at_choice,
                        &mut recording,
                    );
                    let replayed_trace = recording.into_trace();
                    match decision {
                        None => mismatches.push(ReplayMismatch::MissingDecision {
                            act_seq: record.seq,
                            attempt_id: act.attempt_id,
                        }),
                        Some(proposed) => {
                            if replayed_trace != act.trace {
                                mismatches.push(ReplayMismatch::TraceDiff {
                                    act_seq: record.seq,
                                    attempt_id: act.attempt_id,
                                    recorded: act.trace.clone(),
                                    replayed: replayed_trace,
                                });
                            }
                            if proposed.intent != act.intent {
                                mismatches.push(ReplayMismatch::IntentDiff {
                                    act_seq: record.seq,
                                    attempt_id: act.attempt_id,
                                    recorded: act.intent.clone(),
                                    replayed: proposed.intent,
                                });
                            }
                            if proposed.authority != act.authority {
                                mismatches.push(ReplayMismatch::AuthorityDiff {
                                    act_seq: record.seq,
                                    attempt_id: act.attempt_id,
                                    recorded: act.authority.clone(),
                                    replayed: proposed.authority,
                                });
                            }
                        }
                    }

                    // Consume matching pending trigger obligation if fulfilled by this valid act!
                    if let Some(ref p) = pending_disk_trigger {
                        if act.applied_cut >= p.expected_at_cut
                            && act.trigger == p.trigger
                            && act.intent == p.proposed.intent
                            && act.authority == p.proposed.authority
                        {
                            pending_disk_trigger = None;
                        }
                    }
                    if let Some(eid) = intent_entry_id(&act.intent) {
                        let cursor_matches = match pending_cursor_triggers.get(eid) {
                            Some(p) => {
                                act.applied_cut >= p.expected_at_cut
                                    && act.trigger == p.trigger
                                    && act.intent == p.proposed.intent
                                    && act.authority == p.proposed.authority
                            }
                            None => false,
                        };
                        if cursor_matches {
                            pending_cursor_triggers.remove(eid);
                        }
                        let connect_matches = match pending_connect_triggers.get(eid) {
                            Some(p) => {
                                act.applied_cut >= p.expected_at_cut
                                    && act.trigger == p.trigger
                                    && act.intent == p.proposed.intent
                                    && act.authority == p.proposed.authority
                            }
                            None => false,
                        };
                        if connect_matches {
                            pending_connect_triggers.remove(eid);
                        }
                    }
                }
            }
        }

        // Advance evidenced state through `record`.
        if let Some(ended_eid) =
            apply_record_to_option(&mut state_at_prefix, &record, Some(tape_dir))?
        {
            ended_cut_by_entry.insert(ended_eid, Seq(record.seq.0 + 1));
        }

        // Update `last_supervisor_cut` on every supervisor-authored state record so no subsequent
        // act can claim an `applied_cut` predating an already-applied supervisor transition.
        if let What::Stated { channel, bytes, .. } = &record.what {
            let is_supervisor_state = matches!(
                channel.as_str(),
                CHANNEL_PLAN
                    | CHANNEL_ACT
                    | CHANNEL_HANDOFF
                    | CHANNEL_OUTCOME
                    | CHANNEL_HOST
                    | CHANNEL_CURSOR
                    | CHANNEL_GOVERNANCE
                    | CHANNEL_GRAPH_DELTA
            );
            if is_supervisor_state {
                last_supervisor_cut = Seq(record.seq.0 + 1);
            }

            if channel == CHANNEL_PLAN {
                if let (Some(factory), Some(sup)) = (policy_factory, &state_at_prefix) {
                    dynamic_policy = Some(factory(sup.plan()));
                }
            }

            let active_policy: Option<&dyn AcquisitionPolicy> = match fixed_policy {
                Some(p) => Some(p),
                None => dynamic_policy.as_deref(),
            };

            // 2. Register post-record required trigger obligations.
            if channel == CHANNEL_HOST {
                if let (Some(sup), Some(pol)) = (&state_at_prefix, active_policy) {
                    let after_cut = Seq(record.seq.0 + 1);
                    let state_ref: &dyn StateView = sup;
                    let mut recording = RecordingView::new(state_ref);
                    let required =
                        pol.decide(&Trigger::DiskCheck, after_cut, record.at, &mut recording);
                    let expected_trace = recording.into_trace();
                    required_triggers_checked += 1;
                    if let Some(proposed) = required {
                        pending_disk_trigger = Some(PendingTriggerObligation {
                            trigger: Trigger::DiskCheck,
                            expected_at_cut: after_cut,
                            proposed,
                            expected_trace,
                        });
                    }
                }
            } else if channel == CHANNEL_CURSOR {
                let cursor_stmt = CursorStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                if let (Some(sup), Some(pol)) = (&state_at_prefix, active_policy) {
                    let after_cut = Seq(record.seq.0 + 1);
                    let trigger = Trigger::Record(record.seq);
                    let state_ref: &dyn StateView = sup;
                    let mut recording = RecordingView::new(state_ref);
                    let required = pol.decide(&trigger, after_cut, record.at, &mut recording);
                    let expected_trace = recording.into_trace();
                    required_triggers_checked += 1;
                    if let Some(proposed) = required {
                        pending_cursor_triggers.insert(
                            cursor_stmt.entry_id,
                            PendingTriggerObligation {
                                trigger,
                                expected_at_cut: after_cut,
                                proposed,
                                expected_trace,
                            },
                        );
                    }
                }
            } else if channel == CHANNEL_HANDOFF {
                let handoff_stmt = HandoffStatement::decode(bytes).map_err(|err| {
                    SupervisorError::CorruptStatement {
                        seq: record.seq,
                        channel: channel.clone(),
                        detail: format!("{err:?}"),
                    }
                })?;
                if matches!(
                    handoff_stmt.result,
                    HandoffResult::AcceptedByTransport { .. }
                ) {
                    if let (Some(sup), Some(pol)) = (&state_at_prefix, active_policy) {
                        let is_open_handoff = match sup.attempts().get(&handoff_stmt.attempt_id) {
                            Some(t) => match &t.act.intent {
                                ActIntent::OpenStream { entry_id, .. } => Some(entry_id.clone()),
                                ActIntent::Subscribe { .. }
                                | ActIntent::Unsubscribe { .. }
                                | ActIntent::RotateDepthSlot { .. }
                                | ActIntent::PagedRead { .. }
                                | ActIntent::FetchDocument { .. }
                                | ActIntent::NtpSync { .. }
                                | ActIntent::CloseStream { .. }
                                | ActIntent::StopDesk { .. } => None,
                            },
                            None => None,
                        };
                        if let Some(eid) = is_open_handoff {
                            let after_cut = Seq(record.seq.0 + 1);
                            let trigger = Trigger::Record(record.seq);
                            let state_ref: &dyn StateView = sup;
                            let mut recording = RecordingView::new(state_ref);
                            let required =
                                pol.decide(&trigger, after_cut, record.at, &mut recording);
                            let expected_trace = recording.into_trace();
                            required_triggers_checked += 1;
                            if let Some(proposed) = required {
                                pending_connect_triggers.insert(
                                    eid,
                                    PendingTriggerObligation {
                                        trigger,
                                        expected_at_cut: after_cut,
                                        proposed,
                                        expected_trace,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // Flush any pending allowance violation or unfulfilled trigger obligations at end of tape.
    if let Some((_, mismatch)) = pending_allowance_check.take() {
        mismatches.push(mismatch);
    }
    flush_pending_triggers(
        &mut pending_disk_trigger,
        &mut pending_cursor_triggers,
        &mut pending_connect_triggers,
        &mut mismatches,
    );

    // 3. Final Startup completeness check for the active plan if not already checked.
    let final_policy: Option<&dyn AcquisitionPolicy> = match fixed_policy {
        Some(p) => Some(p),
        None => dynamic_policy.as_deref(),
    };
    if !startup_checked_for_plan {
        if let (Some(final_sup), Some(pol)) = (&state_at_prefix, final_policy) {
            check_missing_startup_acts(
                final_sup,
                final_sup.applied_cut(),
                last_stamp,
                pol,
                &mut required_triggers_checked,
                &mut mismatches,
            );
        }
    }

    Ok(ReplayReport {
        records_read,
        acts_checked,
        required_triggers_checked,
        mismatches,
    })
}

fn check_missing_startup_acts(
    sup: &Supervisor,
    at_cut: Seq,
    at_stamp: Stamp,
    policy: &dyn AcquisitionPolicy,
    required_triggers_checked: &mut u64,
    mismatches: &mut Vec<ReplayMismatch>,
) {
    if sup.desk_stopped() {
        return;
    }
    if let Some(disk) = sup.last_disk() {
        if disk.decision == HostDiskDecision::StopNearFloor {
            return;
        }
    }
    let mut probe = sup.clone();
    let max_steps = probe.plan().entries.len().max(1);
    for _ in 0..max_steps {
        let state_ref: &dyn StateView = &probe;
        let mut recording = RecordingView::new(state_ref);
        let still_required = policy.decide(&Trigger::Startup, at_cut, at_stamp, &mut recording);
        let expected_trace = recording.into_trace();
        *required_triggers_checked += 1;
        match still_required {
            None => break,
            Some(proposed) => {
                mismatches.push(ReplayMismatch::MissingRequiredAct {
                    trigger: Trigger::Startup,
                    expected_at_cut: at_cut,
                    expected_intent: proposed.intent.clone(),
                    expected_trace,
                });
                match intent_entry_id(&proposed.intent) {
                    Some(eid) => {
                        probe.started_entries.insert(eid.to_owned());
                    }
                    None => break,
                }
            }
        }
    }
}

/// Reconstruct the exact supervisor state strictly from all records with `record.seq < cut`.
pub fn reconstruct_at_cut(
    records: &[Record],
    cut: Seq,
) -> Result<Option<Supervisor>, SupervisorError> {
    let mut sup: Option<Supervisor> = None;
    for rec in records {
        if rec.seq >= cut {
            break;
        }
        let _ = apply_record_to_option(&mut sup, rec, None)?;
    }
    Ok(sup)
}
