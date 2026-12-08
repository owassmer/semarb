//! `desk record`: the unified, observer-free capture engine across all lawful markets and sources
//! (`2026-12-07-capture.md`).
//!
//! Modules:
//! - [`plan`]: strict versioned capture plan grammar (`deny_unknown_fields`, divisibility chain).
//! - [`statements`]: lossless binary codecs for every `capture/*` tape statement channel.
//! - [`host_disk`]: zero-`unsafe` `statvfs` volume free-space guard (`capture/host`).
//! - [`graph`]: signed DBSP `VersionedGraph`, snapshot reconciliation, exact bidirectional
//!   pull+push closure, Rule 5.3(n)(vii)-clean `ChosenLegSetTracker`, and `SlotRotator`.
//! - [`supervisor`]: single-owner supervisor, local capability gate, centralized allowances,
//!   act-before-bytes (`receipt.sync()`), crash recovery, and read-trace replay verification.
//! - [`stream_runner`]: blocking wakeable OS stream threads, pre-filter continuity accounting,
//!   and the [`stream_runner::FrameProjector`] seam where `rust/codec` grammars attach.
//! - [`grammars`]: channel-driven `rust/codec` session-grammar adapters keyed by `Opened.channel`.

pub mod grammars;
pub mod graph;
pub mod host_disk;
pub mod plan;
pub mod statements;
pub mod stream_runner;
pub mod supervisor;

pub use stream_runner::{AcquisitionEffect, ProtocolWorkerPool};
pub use supervisor::{SyncedActWitness, UnitSendToken};

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use tape::receipt::{self, Clock, Feed, Receipt, Shut, Tape};
use tape::record::{Digest, Seq, Stamp};
use tape::this_run;
use wire::tls::TrustStore;

use crate::host_disk::check_disk_guard;
use crate::plan::{
    AllowanceSpec, AuthSpec, CapturePlan, ChosenSetSignal, DiskGuard, EntryAuthority, PlanEntry,
    PlanTapeSettings, RootRule, StreamForm, SubscriptionMode, TransportConfig, TransportKind,
};
use crate::statements::{
    ActIntent, HostDiskDecision, HostReadingStatement, IssuedAuthority, OutcomeKind, Trigger,
};
use crate::stream_runner::{FrameProjector, StreamEvent};
use crate::supervisor::{
    replay_verify_with_policy_factory, AcquisitionPolicy, IssueOutcome, ProposedAct, RecordingView,
    StateView, Supervisor, SupervisorError,
};

/// Canonical deterministic policy used by both live `desk record` and `desk capture verify-replay`.
///
/// Every read passes through [`RecordingView`], explicitly reading `plan_digest`, `disk_decision`,
/// and `governance_rule(entry_id)` (producing [`statements::TraceReply::Empty`] when no override
/// exists, so a later governance rule invalidates reuse per `emptyGovernanceReadDetectsNewRule`).
#[derive(Debug, Clone)]
pub struct PlanPolicy {
    plan: CapturePlan,
}

impl PlanPolicy {
    pub fn new(plan: CapturePlan) -> Self {
        Self { plan }
    }
}

impl AcquisitionPolicy for PlanPolicy {
    fn decide(
        &self,
        trigger: &Trigger,
        _applied_cut: Seq,
        clock: Stamp,
        view: &mut RecordingView<'_, dyn StateView>,
    ) -> Option<ProposedAct> {
        let _ = view.plan_digest();

        // Once the desk has issued `StopDesk`, no further acts are admissible on any trigger.
        if view.desk_stopped() {
            return None;
        }

        // Check global disk-floor decision first on every trigger.
        if view.disk_decision().as_deref() == Some("stop_near_floor") {
            return Some(ProposedAct {
                entry_id: None,
                authority: IssuedAuthority {
                    route: "desk/local".to_owned(),
                    account: "desk".to_owned(),
                    operation: "stop_desk".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: String::new(),
                    allowance_cost: 0,
                    read_only_enforced: true,
                },
                intent: ActIntent::StopDesk {
                    reason: "host_disk_near_floor".to_owned(),
                },
            });
        }

        match trigger {
            Trigger::DiskCheck => None,
            Trigger::Shutdown => Some(ProposedAct {
                entry_id: None,
                authority: IssuedAuthority {
                    route: "desk/local".to_owned(),
                    account: "desk".to_owned(),
                    operation: "stop_desk".to_owned(),
                    max_cash_effect_micros: 0,
                    allowance_key: String::new(),
                    allowance_cost: 0,
                    read_only_enforced: true,
                },
                intent: ActIntent::StopDesk {
                    reason: "requested_shutdown".to_owned(),
                },
            }),
            Trigger::Record(_) => {
                // 1. Connected streaming entries declaring a feed or initial/desired subjects
                //    need their authorized opening subscription issued before data arrives.
                for entry in &self.plan.entries {
                    let is_streaming = matches!(
                        entry.transport,
                        TransportKind::WebSocketTls | TransportKind::TwsTcp
                    );
                    if !is_streaming {
                        continue;
                    }
                    let subjects: Vec<String> = match view.desired_scope(&entry.id) {
                        Some(desired) if !desired.is_empty() => desired,
                        Some(_) | None => entry.initial_subjects.clone(),
                    };
                    let ready_to_sub = match entry.subscription_mode {
                        SubscriptionMode::SubjectScoped => !subjects.is_empty(),
                        SubscriptionMode::WholeChannel => {
                            entry.feed.is_some() || !subjects.is_empty()
                        }
                    };
                    if !ready_to_sub {
                        continue;
                    }
                    if !view.entry_connected(&entry.id) || view.entry_subscribed(&entry.id) {
                        continue;
                    }
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: "subscribe".to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent: ActIntent::Subscribe {
                            entry_id: entry.id.clone(),
                            subjects,
                        },
                    });
                }

                // 2. Derive the next single-page continuation act strictly from an evidenced
                //    cursor already committed on tape, respecting governance, open attempts, and
                //    allowance.
                for entry in &self.plan.entries {
                    let Some(next_target) = view.pending_cursor(&entry.id) else {
                        continue;
                    };
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: "paged_read".to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent: ActIntent::PagedRead {
                            entry_id: entry.id.clone(),
                            target: entry.endpoint.clone(),
                            cursor: Some(next_target),
                        },
                    });
                }
                None
            }
            Trigger::Timer { .. } => {
                // 1. Resume any evidenced pending cursor whose allowance window has reopened.
                for entry in &self.plan.entries {
                    let Some(next_target) = view.pending_cursor(&entry.id) else {
                        continue;
                    };
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: "paged_read".to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent: ActIntent::PagedRead {
                            entry_id: entry.id.clone(),
                            target: entry.endpoint.clone(),
                            cursor: Some(next_target),
                        },
                    });
                }

                // 2. Launch any unstarted entry that was initially blocked on shared allowance or
                //    governance at `Trigger::Startup` once it becomes eligible.
                for entry in &self.plan.entries {
                    if view.entry_started(&entry.id) {
                        continue;
                    }
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    let (op, intent) = match entry.transport {
                        TransportKind::NtpUdp => (
                            "ntp_sync",
                            ActIntent::NtpSync {
                                entry_id: entry.id.clone(),
                                peer: entry.connect_addr.clone(),
                            },
                        ),
                        TransportKind::Http1Tls => match entry.form {
                            StreamForm::PagedRead => {
                                let resumed = view.pending_cursor(&entry.id);
                                (
                                    "paged_read",
                                    ActIntent::PagedRead {
                                        entry_id: entry.id.clone(),
                                        target: entry.endpoint.clone(),
                                        cursor: resumed,
                                    },
                                )
                            }
                            StreamForm::Document
                            | StreamForm::NumberedPerSubscription
                            | StreamForm::Unnumbered
                            | StreamForm::NumberedPerConnection
                            | StreamForm::RequestScopedCallbacks => (
                                "fetch_document",
                                ActIntent::FetchDocument {
                                    entry_id: entry.id.clone(),
                                    target: entry.endpoint.clone(),
                                },
                            ),
                        },
                        TransportKind::FtpPassive => (
                            "fetch_document",
                            ActIntent::FetchDocument {
                                entry_id: entry.id.clone(),
                                target: entry.endpoint.clone(),
                            },
                        ),
                        TransportKind::WebSocketTls | TransportKind::TwsTcp => (
                            "open_stream",
                            ActIntent::OpenStream {
                                entry_id: entry.id.clone(),
                                origin: entry.origin.clone(),
                                channel: entry.channel.clone(),
                                endpoint: entry.endpoint.clone(),
                            },
                        ),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: op.to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent,
                    });
                }

                // 3. Reconnect any started streaming entry whose transport ended while the desk is
                //    active, under governance and centralized allowance.
                for entry in &self.plan.entries {
                    let is_streaming = matches!(
                        entry.transport,
                        TransportKind::WebSocketTls | TransportKind::TwsTcp
                    );
                    if !is_streaming {
                        continue;
                    }
                    if !view.entry_started(&entry.id) || view.entry_connected(&entry.id) {
                        continue;
                    }
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: "open_stream".to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent: ActIntent::OpenStream {
                            entry_id: entry.id.clone(),
                            origin: entry.origin.clone(),
                            channel: entry.channel.clone(),
                            endpoint: entry.endpoint.clone(),
                        },
                    });
                }

                // 4. Advance connected streaming entries whose desired scope became ready after
                //    initial connect.
                for entry in &self.plan.entries {
                    let is_streaming = matches!(
                        entry.transport,
                        TransportKind::WebSocketTls | TransportKind::TwsTcp
                    );
                    if !is_streaming {
                        continue;
                    }
                    if !view.entry_connected(&entry.id) || view.entry_subscribed(&entry.id) {
                        continue;
                    }
                    let subjects: Vec<String> = match view.desired_scope(&entry.id) {
                        Some(desired) if !desired.is_empty() => desired,
                        Some(_) | None => entry.initial_subjects.clone(),
                    };
                    let ready_to_sub = match entry.subscription_mode {
                        SubscriptionMode::SubjectScoped => !subjects.is_empty(),
                        SubscriptionMode::WholeChannel => {
                            entry.feed.is_some() || !subjects.is_empty()
                        }
                    };
                    if !ready_to_sub {
                        continue;
                    }
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: "subscribe".to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent: ActIntent::Subscribe {
                            entry_id: entry.id.clone(),
                            subjects,
                        },
                    });
                }

                // 5. Re-poll started non-streaming entries whose declared `refresh_every_secs`
                //    interval has elapsed with zero active local work and no pending cursor.
                for entry in &self.plan.entries {
                    let Some(secs) = entry.refresh_every_secs else {
                        continue;
                    };
                    if secs == 0
                        || matches!(
                            entry.transport,
                            TransportKind::WebSocketTls | TransportKind::TwsTcp
                        )
                    {
                        continue;
                    }
                    if !view.entry_started(&entry.id) {
                        continue;
                    }
                    if view.pending_cursor(&entry.id).is_some() {
                        continue;
                    }
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    let Some(last_ns) = view.last_entry_act_mono_ns(&entry.id) else {
                        continue;
                    };
                    let Some(interval_ns) = secs.checked_mul(1_000_000_000) else {
                        continue;
                    };
                    if !clock
                        .monotonic_ns
                        .checked_sub(last_ns)
                        .is_some_and(|elapsed| elapsed >= interval_ns)
                    {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    let (op, intent) = match entry.transport {
                        TransportKind::NtpUdp => (
                            "ntp_sync",
                            ActIntent::NtpSync {
                                entry_id: entry.id.clone(),
                                peer: entry.connect_addr.clone(),
                            },
                        ),
                        TransportKind::Http1Tls => match entry.form {
                            StreamForm::PagedRead => (
                                "paged_read",
                                ActIntent::PagedRead {
                                    entry_id: entry.id.clone(),
                                    target: entry.endpoint.clone(),
                                    cursor: None,
                                },
                            ),
                            StreamForm::Document
                            | StreamForm::NumberedPerSubscription
                            | StreamForm::Unnumbered
                            | StreamForm::NumberedPerConnection
                            | StreamForm::RequestScopedCallbacks => (
                                "fetch_document",
                                ActIntent::FetchDocument {
                                    entry_id: entry.id.clone(),
                                    target: entry.endpoint.clone(),
                                },
                            ),
                        },
                        TransportKind::FtpPassive => (
                            "fetch_document",
                            ActIntent::FetchDocument {
                                entry_id: entry.id.clone(),
                                target: entry.endpoint.clone(),
                            },
                        ),
                        TransportKind::WebSocketTls | TransportKind::TwsTcp => continue,
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: op.to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent,
                    });
                }
                None
            }
            Trigger::Startup => {
                // Find the first unstarted entry without a governance halt, active local work, or
                // exhausted allowance (resuming any recovered continuation cursor ahead of page 1).
                for entry in &self.plan.entries {
                    let gov = view.governance_rule(&entry.id);
                    if gov.as_deref() == Some("halt") {
                        continue;
                    }
                    if view.entry_started(&entry.id) {
                        continue;
                    }
                    if view.pending_local_work(&entry.id) > 0 {
                        continue;
                    }
                    if !view.allowance_available(&entry.allowance_key, 1, clock.monotonic_ns) {
                        continue;
                    }
                    let account = match &entry.authority {
                        EntryAuthority::ReadOnly { account } => account.clone(),
                        EntryAuthority::AuthorizedEffect { account, .. } => account.clone(),
                    };
                    let (op, intent) = match entry.transport {
                        TransportKind::NtpUdp => (
                            "ntp_sync",
                            ActIntent::NtpSync {
                                entry_id: entry.id.clone(),
                                peer: entry.connect_addr.clone(),
                            },
                        ),
                        TransportKind::Http1Tls => match entry.form {
                            StreamForm::PagedRead => {
                                let resumed = view.pending_cursor(&entry.id);
                                (
                                    "paged_read",
                                    ActIntent::PagedRead {
                                        entry_id: entry.id.clone(),
                                        target: entry.endpoint.clone(),
                                        cursor: resumed,
                                    },
                                )
                            }
                            StreamForm::Document
                            | StreamForm::NumberedPerSubscription
                            | StreamForm::Unnumbered
                            | StreamForm::NumberedPerConnection
                            | StreamForm::RequestScopedCallbacks => (
                                "fetch_document",
                                ActIntent::FetchDocument {
                                    entry_id: entry.id.clone(),
                                    target: entry.endpoint.clone(),
                                },
                            ),
                        },
                        TransportKind::FtpPassive => (
                            "fetch_document",
                            ActIntent::FetchDocument {
                                entry_id: entry.id.clone(),
                                target: entry.endpoint.clone(),
                            },
                        ),
                        TransportKind::WebSocketTls | TransportKind::TwsTcp => (
                            "open_stream",
                            ActIntent::OpenStream {
                                entry_id: entry.id.clone(),
                                origin: entry.origin.clone(),
                                channel: entry.channel.clone(),
                                endpoint: entry.endpoint.clone(),
                            },
                        ),
                    };
                    return Some(ProposedAct {
                        entry_id: Some(entry.id.clone()),
                        authority: IssuedAuthority {
                            route: entry.endpoint.clone(),
                            account,
                            operation: op.to_owned(),
                            max_cash_effect_micros: 0,
                            allowance_key: entry.allowance_key.clone(),
                            allowance_cost: 1,
                            read_only_enforced: true,
                        },
                        intent,
                    });
                }
                None
            }
        }
    }
}

/// Summary returned when [`run_record_session`] stops cleanly or on disk/storage floor.
#[derive(Debug, Clone)]
pub struct RecordSummary {
    pub stop_reason: String,
    pub final_cut_next: Seq,
    pub acts_issued: usize,
    pub stopped_on_disk_floor: bool,
    pub tape_shut_seen: bool,
}

pub type DiskProbeFn =
    Box<dyn Fn(&Path, &DiskGuard) -> std::io::Result<HostReadingStatement> + Send>;
pub type ProjectorFactoryFn =
    Box<dyn Fn(&PlanEntry) -> Result<Box<dyn FrameProjector>, String> + Send>;

/// Injectable runtime hooks so production `desk record` and deterministic loopback tests share
/// 100% of the same supervisor loop and stream machinery.
pub struct RecordRuntime {
    pub trust: TrustStore,
    pub clock: Clock,
    pub max_duration: Option<Duration>,
    pub disk_probe: DiskProbeFn,
    pub projector_factory: ProjectorFactoryFn,
}

impl RecordRuntime {
    pub fn live() -> Result<Self, String> {
        let trust = TrustStore::webpki_mozilla();
        let clock: Clock = Arc::new(this_run::now);
        Ok(Self {
            trust,
            clock,
            max_duration: None,
            disk_probe: Box::new(check_disk_guard),
            projector_factory: Box::new(grammars::projector_for_entry),
        })
    }
}

/// Live handle to an active [`CaptureEngine`] session running in the background while streaming
/// every committed tape record to zero or more live [`tape::receipt::Feed`] consumers.
pub struct CaptureHandle {
    receipt: Receipt,
    stop_tx: Sender<String>,
    join: JoinHandle<Result<RecordSummary, SupervisorError>>,
}

impl CaptureHandle {
    /// Shared receipt for appending additional desk statements onto the same single tape.
    pub fn receipt(&self) -> &Receipt {
        &self.receipt
    }

    /// Request an orderly `Trigger::Shutdown` stop (`Why::Desk` on every live transport).
    pub fn request_stop(&self, reason: impl Into<String>) {
        let _ = self.stop_tx.send(reason.into());
    }

    /// Wait for the capture session to finish cleanly and return its final [`RecordSummary`].
    pub fn join(self) -> Result<RecordSummary, SupervisorError> {
        let Self {
            receipt: _keep_receipt,
            stop_tx: _keep_stop_tx,
            join,
        } = self;
        match join.join() {
            Ok(res) => res,
            Err(_) => Err(SupervisorError::Plan(plan::PlanError(
                "capture session thread panicked".to_owned(),
            ))),
        }
    }
}

/// Entrypoint for launching a live `desk record` capture engine with live [`tape::receipt::Feed`]
/// fan-out to downstream consumers (`exact` view, latent space, trading loop) over the single tape.
pub struct CaptureEngine;

impl CaptureEngine {
    /// Validate `plan`, preflight all grammar projectors, open the single tape with `extra_feeds`
    /// live consumer feeds, state `capture/plan` durably, and start the supervisor + stateless
    /// [`ProtocolWorkerPool`] thread.
    pub fn start(
        plan: CapturePlan,
        plan_bytes: Vec<u8>,
        plan_digest: Digest,
        tape_dir: PathBuf,
        runtime: RecordRuntime,
        extra_feeds: usize,
    ) -> Result<(CaptureHandle, Vec<Feed>), SupervisorError> {
        let (supervisor, tape, feeds) = prepare_session(
            &plan,
            plan_bytes,
            plan_digest,
            &tape_dir,
            &runtime,
            extra_feeds,
        )?;
        let receipt = tape.receipt();
        let (stop_tx, stop_rx) = mpsc::channel();
        let join = thread::Builder::new()
            .name("capture-supervisor".to_owned())
            .spawn(move || {
                run_opened_session(plan, supervisor, tape, tape_dir, runtime, Some(stop_rx))
            })
            .map_err(|err| SupervisorError::Directory(tape::directory::Error::Io(err)))?;
        Ok((
            CaptureHandle {
                receipt,
                stop_tx,
                join,
            },
            feeds,
        ))
    }
}

fn prepare_session(
    plan: &CapturePlan,
    plan_bytes: Vec<u8>,
    plan_digest: Digest,
    tape_dir: &Path,
    runtime: &RecordRuntime,
    extra_feeds: usize,
) -> Result<(Supervisor, Tape, Vec<Feed>), SupervisorError> {
    plan.validate()?;
    if let Err(reason) = grammars::validate_cross_entry_grammars(plan) {
        return Err(SupervisorError::Plan(plan::PlanError(reason)));
    }
    // Preflight grammar resolution for every entry BEFORE opening the tape or any socket so an
    // unregistered channel or invalid grammar parameter fails immediately with zero side effects.
    for entry in &plan.entries {
        if let Err(reason) = (runtime.projector_factory)(entry) {
            return Err(SupervisorError::Plan(plan::PlanError(reason)));
        }
    }
    // Acquire the tape writer lock FIRST so recovery is strictly bound under the exclusive lock
    // to the exact committed predecessor cut (`predecessor_cut = receipt.run().0`).
    let run_id = this_run::run()
        .map_err(|err| SupervisorError::Directory(tape::directory::Error::Io(err)))?;
    let settings = plan.tape.to_receipt_settings(extra_feeds);
    let (tape, feeds) = receipt::open(tape_dir, &settings, run_id, runtime.clock.clone())?;
    let receipt = tape.receipt();
    let predecessor_cut = receipt.run().0;

    let mut supervisor = if predecessor_cut.0 > 0 {
        match Supervisor::recover_from_tape_up_to(tape_dir, predecessor_cut) {
            Ok(mut recovered) => {
                // `receipt::open` just wrote `What::Began` at `predecessor_cut`; apply the exact
                // same new-run transition as `apply_record_to_option` before stating the plan!
                recovered.on_new_run_began();
                recovered.advance_applied_cut(Seq(predecessor_cut.0 + 1));
                recovered.replace_plan(plan.clone(), plan_digest)?;
                recovered
            }
            Err(SupervisorError::NoPlanOnTape) => {
                let mut fresh = Supervisor::new(plan.clone(), plan_digest)?;
                fresh.advance_applied_cut(Seq(predecessor_cut.0 + 1));
                fresh
            }
            Err(err) => {
                let _ = tape.close();
                return Err(err);
            }
        }
    } else {
        let mut fresh = Supervisor::new(plan.clone(), plan_digest)?;
        fresh.advance_applied_cut(Seq(1));
        fresh
    };
    supervisor.set_tape_dir(tape_dir);
    supervisor.state_plan(&receipt, plan_bytes, (runtime.clock)())?;
    Ok((supervisor, tape, feeds))
}

/// Run a full `desk record` session for `plan` into `tape_dir` using `runtime`.
///
/// Guarantees:
/// 1. States `capture/plan` and syncs durably before any socket opens.
/// 2. Checks the host volume disk floor (`capture/host`) before startup and periodically.
/// 3. Runs the single supervisor loop + stateless [`ProtocolWorkerPool`]: every act is stated and
///    synced (`receipt.sync()`) BEFORE its transport command leaves on the worker thread.
/// 4. On disk floor trigger, `max_duration`, or storage `Shut`, wakes every stream thread to close
///    with `Why::Desk`, joins every thread, and closes the `Tape` with its final durable mark.
pub fn run_record_session(
    plan: CapturePlan,
    plan_bytes: Vec<u8>,
    plan_digest: Digest,
    tape_dir: &Path,
    runtime: RecordRuntime,
) -> Result<RecordSummary, SupervisorError> {
    let (supervisor, tape, _feeds) =
        prepare_session(&plan, plan_bytes, plan_digest, tape_dir, &runtime, 0)?;
    run_opened_session(
        plan,
        supervisor,
        tape,
        tape_dir.to_path_buf(),
        runtime,
        None,
    )
}

fn witness_to_acquisition_effect(
    plan: &CapturePlan,
    witness: SyncedActWitness,
) -> Option<AcquisitionEffect> {
    match witness.intent().clone() {
        ActIntent::OpenStream { entry_id, .. } => {
            let entry = plan.entries.iter().find(|e| e.id == entry_id).cloned()?;
            Some(AcquisitionEffect::OpenStream { entry, witness })
        }
        ActIntent::Subscribe { entry_id, .. }
        | ActIntent::Unsubscribe { entry_id, .. }
        | ActIntent::RotateDepthSlot { entry_id, .. } => {
            Some(AcquisitionEffect::SendOnStream { entry_id, witness })
        }
        ActIntent::PagedRead {
            entry_id, cursor, ..
        } => {
            let entry = plan.entries.iter().find(|e| e.id == entry_id).cloned()?;
            Some(AcquisitionEffect::PagedRead {
                entry,
                witness,
                cursor,
            })
        }
        ActIntent::FetchDocument { entry_id, .. } => {
            let entry = plan.entries.iter().find(|e| e.id == entry_id).cloned()?;
            Some(AcquisitionEffect::FetchDocument { entry, witness })
        }
        ActIntent::NtpSync { entry_id, .. } => {
            let entry = plan.entries.iter().find(|e| e.id == entry_id).cloned()?;
            Some(AcquisitionEffect::NtpPoll { entry, witness })
        }
        ActIntent::CloseStream { entry_id, reason } => Some(AcquisitionEffect::CloseStream {
            entry_id,
            witness: Some(witness),
            reason,
        }),
        ActIntent::StopDesk { .. } => None,
    }
}

/// A step of the supervisor that failed, said on standard error with what was being done. The
/// recording goes on: one entry's failed step does not stop the other streams. (A failure of
/// the tape itself stops the session where it is met.) This says the failure and does not
/// state it on the tape, which is the gap the stateless recorder closes.
fn said<T>(doing: &str, result: Result<T, SupervisorError>) -> Option<T> {
    match result {
        Ok(value) => Some(value),
        Err(error) => {
            eprintln!("capture: {doing}: {error}");
            None
        }
    }
}

fn run_opened_session(
    plan: CapturePlan,
    mut supervisor: Supervisor,
    tape: Tape,
    tape_dir: PathBuf,
    runtime: RecordRuntime,
    stop_rx: Option<Receiver<String>>,
) -> Result<RecordSummary, SupervisorError> {
    let receipt = tape.receipt();
    let RecordRuntime {
        trust,
        clock,
        max_duration,
        disk_probe,
        projector_factory,
    } = runtime;

    // Check host volume free space immediately before opening any socket.
    let initial_disk = (disk_probe)(&tape_dir, &plan.disk_guard)
        .map_err(|err| SupervisorError::Directory(tape::directory::Error::Io(err)))?;
    let initial_stop = initial_disk.decision == HostDiskDecision::StopNearFloor;
    let initial_disk_at = (clock)();
    supervisor.state_host_reading(&receipt, initial_disk, initial_disk_at)?;

    let policy = PlanPolicy::new(plan.clone());
    if initial_stop {
        let _ = supervisor.evaluate_and_issue(
            &receipt,
            &policy,
            Trigger::DiskCheck,
            initial_disk_at,
        )?;
        let cut = tape.close()?;
        return Ok(RecordSummary {
            stop_reason: "host_disk_near_floor_at_startup".to_owned(),
            final_cut_next: cut.next,
            acts_issued: supervisor.attempts().len(),
            stopped_on_disk_floor: true,
            tape_shut_seen: false,
        });
    }

    let (ev_tx, ev_rx): (Sender<StreamEvent>, Receiver<StreamEvent>) = mpsc::channel();
    let mut workers = ProtocolWorkerPool::new(
        trust,
        clock.clone(),
        plan.transport_config.clone(),
        projector_factory,
        ev_tx,
    );

    // Launch all startup entries through the supervisor's durable act-before-bytes path.
    for _ in 0..plan.entries.len() {
        let clock_now = (clock)();
        match supervisor.evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock_now)? {
            None => break,
            Some(IssueOutcome::RefusedLocalCapability { .. }) => continue,
            Some(IssueOutcome::Issued { witness, .. }) => {
                if let Some(effect) = witness_to_acquisition_effect(&plan, witness) {
                    workers.dispatch(effect, &receipt);
                }
            }
        }
    }

    let started = Instant::now();
    let disk_every = Duration::from_millis(plan.disk_guard.check_every_ms);
    let mut last_disk_check = Instant::now();
    let timer_every = Duration::from_millis(50);
    let mut last_timer_tick = Instant::now();
    let mut stop_reason = "completed".to_owned();
    let mut stopped_on_disk_floor = false;
    let mut tape_shut_seen = false;

    let has_streaming_entries = plan.entries.iter().any(|e| {
        matches!(
            e.transport,
            TransportKind::WebSocketTls | TransportKind::TwsTcp
        )
    });

    // Single supervisor event loop: handles stream handoffs/outcomes/graph deltas, non-starving
    // periodic timer ticks (including `refresh_every_secs`), worker reaping, external stop signals,
    // and disk guard.
    loop {
        workers.reap_finished_workers();

        if let Some(ref rx) = stop_rx {
            if let Ok(reason) = rx.try_recv() {
                stop_reason = reason;
                let _ = said(
                    "issuing the stop",
                    supervisor.evaluate_and_issue(&receipt, &policy, Trigger::Shutdown, (clock)()),
                );
                break;
            }
        }

        if let Some(max_dur) = max_duration {
            if started.elapsed() >= max_dur {
                stop_reason = "max_duration_elapsed".to_owned();
                let _ = said(
                    "issuing the stop",
                    supervisor.evaluate_and_issue(&receipt, &policy, Trigger::Shutdown, (clock)()),
                );
                break;
            }
        }

        if last_disk_check.elapsed() >= disk_every {
            last_disk_check = Instant::now();
            match (disk_probe)(&tape_dir, &plan.disk_guard) {
                Ok(reading) => {
                    let near_floor = reading.decision == HostDiskDecision::StopNearFloor;
                    let disk_at = (clock)();
                    match supervisor.state_host_reading(&receipt, reading, disk_at) {
                        Ok(_) => {}
                        Err(SupervisorError::Tape(shut)) => {
                            stop_reason = format!("tape_shut: {shut}");
                            tape_shut_seen = true;
                            break;
                        }
                        Err(error) => {
                            eprintln!("capture: stating the host's disk reading: {error}");
                        }
                    }
                    if near_floor {
                        stopped_on_disk_floor = true;
                        stop_reason = "host_disk_near_floor".to_owned();
                        let _ = said(
                            "issuing the stop at the disk floor",
                            supervisor.evaluate_and_issue(
                                &receipt,
                                &policy,
                                Trigger::DiskCheck,
                                disk_at,
                            ),
                        );
                        break;
                    }
                }
                Err(err) => {
                    stop_reason = format!("disk_probe_failed: {err}");
                    break;
                }
            }
        }

        // Non-starving monotonic timer tick: advances parked cursors, launches allowance-deferred
        // startup entries, reconnects ended streaming entries, issues newly ready scope
        // subscriptions, and schedules due `refresh_every_secs` polls even under continuous inbound
        // traffic where `ev_rx.recv_timeout` never hits `Timeout`.
        if last_timer_tick.elapsed() >= timer_every {
            last_timer_tick = Instant::now();
            let tick_at = (clock)();
            if supervisor.has_pending_cursors()
                || supervisor.has_unstarted_eligible_entry(tick_at.monotonic_ns)
                || supervisor.has_disconnected_streaming_entry()
                || supervisor.has_pending_subscription()
                || supervisor.has_due_refresh_entry(tick_at.monotonic_ns)
            {
                match supervisor.evaluate_and_issue(
                    &receipt,
                    &policy,
                    Trigger::Timer {
                        deadline_mono_ns: tick_at.monotonic_ns,
                    },
                    tick_at,
                ) {
                    Ok(Some(IssueOutcome::Issued { witness, .. })) => {
                        if let Some(effect) = witness_to_acquisition_effect(&plan, witness) {
                            workers.dispatch(effect, &receipt);
                        }
                    }
                    Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                    Err(SupervisorError::Tape(shut)) => {
                        stop_reason = format!("tape_shut: {shut}");
                        tape_shut_seen = true;
                        break;
                    }
                    Err(error) => eprintln!("capture: an act was not issued: {error}"),
                }
            }
        }

        let wait_timeout = Duration::from_millis(50);
        match ev_rx.recv_timeout(wait_timeout) {
            Ok(event) => match event {
                StreamEvent::Connected {
                    entry_id,
                    open_attempt_id,
                    stream_id,
                    at,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    if let Some(handoff_seq) = said(
                        "recording a connect's handoff",
                        supervisor.record_handoff(
                            &receipt,
                            open_attempt_id,
                            Some(stream_id),
                            statements::HandoffResult::AcceptedByTransport {
                                sent_seq: stream_id.0,
                            },
                            at,
                        ),
                    ) {
                        match supervisor.evaluate_and_issue(
                            &receipt,
                            &policy,
                            Trigger::Record(handoff_seq),
                            at,
                        ) {
                            Ok(Some(IssueOutcome::Issued { witness, .. })) => {
                                if let Some(effect) = witness_to_acquisition_effect(&plan, witness)
                                {
                                    workers.dispatch(effect, &receipt);
                                }
                            }
                            Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                            Err(SupervisorError::Tape(shut)) => {
                                stop_reason = format!("tape_shut: {shut}");
                                tape_shut_seen = true;
                                break;
                            }
                            Err(error) => eprintln!("capture: an act was not issued: {error}"),
                        }
                    }
                }
                StreamEvent::ConnectFailed {
                    entry_id,
                    open_attempt_id,
                    reason,
                    at,
                } => {
                    let _ = said(
                        "recording a failed connect",
                        supervisor.record_outcome(
                            &receipt,
                            open_attempt_id,
                            OutcomeKind::ConnectFailed(reason),
                            at,
                        ),
                    );
                    workers.remove_ended_stream(&entry_id);
                }
                StreamEvent::SentOnStream {
                    entry_id,
                    stream_id,
                    sent_seq,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    let _ = said(
                        "registering what was sent",
                        supervisor.register_sent_evidence(sent_seq, stream_id),
                    );
                }
                StreamEvent::Handoff {
                    entry_id,
                    attempt_id,
                    stream,
                    result,
                    at,
                } => {
                    if let Some(sid) = stream {
                        register_entry_stream(&mut supervisor, &entry_id, sid);
                        if let statements::HandoffResult::AcceptedByTransport { sent_seq } = &result
                        {
                            if *sent_seq != sid.0 && !supervisor.is_sent_witnessed(*sent_seq) {
                                let _ = said(
                                    "registering what a handoff sent",
                                    supervisor.register_sent_evidence(*sent_seq, sid),
                                );
                            }
                        }
                    }
                    let _ = said(
                        "recording a handoff",
                        supervisor.record_handoff(&receipt, attempt_id, stream, result, at),
                    );
                }
                StreamEvent::Outcome {
                    entry_id,
                    attempt_id,
                    stream,
                    outcome,
                    at,
                } => {
                    if let (Some(sid), OutcomeKind::SettledByOrigin { ack_seq }) =
                        (stream, &outcome)
                    {
                        register_entry_stream(&mut supervisor, &entry_id, sid);
                        let _ = said(
                            "registering an acknowledgement",
                            supervisor.register_received_evidence(*ack_seq, sid),
                        );
                    }
                    let _ = said(
                        "recording an outcome",
                        supervisor.record_outcome(&receipt, attempt_id, outcome, at),
                    );
                }
                StreamEvent::GraphDeltas {
                    entry_id,
                    stream_id,
                    source_seq,
                    deltas,
                    at,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    if said(
                        "registering what was received",
                        supervisor.register_received_evidence(source_seq, stream_id),
                    )
                    .is_some()
                    {
                        match supervisor
                            .state_graph_deltas(&receipt, entry_id, source_seq, &deltas, at)
                        {
                            Ok(_) => {}
                            Err(SupervisorError::Tape(shut)) => {
                                stop_reason = format!("tape_shut: {shut}");
                                tape_shut_seen = true;
                                break;
                            }
                            Err(error) => {
                                eprintln!("capture: stating graph deltas: {error}");
                            }
                        }
                    }
                }
                StreamEvent::PageCursor {
                    entry_id,
                    stream_id,
                    source_seq,
                    next_target,
                    at,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    if said(
                        "registering what was received",
                        supervisor.register_received_evidence(source_seq, stream_id),
                    )
                    .is_some()
                    {
                        match supervisor.state_cursor(
                            &receipt,
                            entry_id,
                            source_seq,
                            Some(next_target),
                            at,
                        ) {
                            Ok(cursor_seq) => {
                                // Single supervisor derives, reserves allowance, and durably issues
                                // the next page strictly against the current stop & allowance state.
                                match supervisor.evaluate_and_issue(
                                    &receipt,
                                    &policy,
                                    Trigger::Record(cursor_seq),
                                    at,
                                ) {
                                    Ok(Some(IssueOutcome::Issued { witness, .. })) => {
                                        if let Some(effect) =
                                            witness_to_acquisition_effect(&plan, witness)
                                        {
                                            workers.dispatch(effect, &receipt);
                                        }
                                    }
                                    Ok(Some(IssueOutcome::RefusedLocalCapability { .. }))
                                    | Ok(None) => {}
                                    Err(SupervisorError::Tape(shut)) => {
                                        stop_reason = format!("tape_shut: {shut}");
                                        tape_shut_seen = true;
                                        break;
                                    }
                                    Err(error) => {
                                        eprintln!("capture: an act was not issued: {error}")
                                    }
                                }
                            }
                            Err(SupervisorError::Tape(shut)) => {
                                stop_reason = format!("tape_shut: {shut}");
                                tape_shut_seen = true;
                                break;
                            }
                            Err(error) => eprintln!("capture: an act was not issued: {error}"),
                        }
                    }
                }
                StreamEvent::Ended {
                    entry_id,
                    stream,
                    ended_seq,
                    ..
                } => {
                    supervisor.mark_stream_ended(&entry_id, stream, ended_seq);
                    workers.remove_ended_stream(&entry_id);
                    if !has_streaming_entries
                        && workers.live_stream_count() == 0
                        && max_duration.is_none()
                    {
                        stop_reason = "all_streams_ended".to_owned();
                        break;
                    }
                }
                StreamEvent::TapeShut { shut, .. } => {
                    stop_reason = format!("tape_shut: {shut}");
                    tape_shut_seen = true;
                    break;
                }
            },
            Err(RecvTimeoutError::Timeout) => {
                // Idle fallback tick (the monotonic non-starving tick above already runs under load).
                let tick_at = (clock)();
                if supervisor.has_pending_cursors()
                    || supervisor.has_unstarted_eligible_entry(tick_at.monotonic_ns)
                    || supervisor.has_disconnected_streaming_entry()
                    || supervisor.has_pending_subscription()
                    || supervisor.has_due_refresh_entry(tick_at.monotonic_ns)
                {
                    match supervisor.evaluate_and_issue(
                        &receipt,
                        &policy,
                        Trigger::Timer {
                            deadline_mono_ns: tick_at.monotonic_ns,
                        },
                        tick_at,
                    ) {
                        Ok(Some(IssueOutcome::Issued { witness, .. })) => {
                            if let Some(effect) = witness_to_acquisition_effect(&plan, witness) {
                                workers.dispatch(effect, &receipt);
                            }
                        }
                        Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                        Err(SupervisorError::Tape(shut)) => {
                            stop_reason = format!("tape_shut: {shut}");
                            tape_shut_seen = true;
                            break;
                        }
                        Err(error) => eprintln!("capture: an act was not issued: {error}"),
                    }
                }
            }
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }

    // Orderly stop: wake every live stream thread so each closes with `Why::Desk` and flushes
    // final `capture/passed_over`, close pooled HTTP keep-alive sockets, and join all worker threads.
    workers.stop_all(&stop_reason);

    // Drain any final events emitted while joining so every handoff, outcome, evidenced graph
    // delta, and unconsumed continuation cursor established by in-flight responses reaches the
    // tape before `Tape::close()`. NEVER issue or spawn new acts during shutdown drain!
    while let Ok(event) = ev_rx.try_recv() {
        match event {
            StreamEvent::SentOnStream {
                entry_id,
                stream_id,
                sent_seq,
            } => {
                register_entry_stream(&mut supervisor, &entry_id, stream_id);
                let _ = said(
                    "registering what was sent",
                    supervisor.register_sent_evidence(sent_seq, stream_id),
                );
            }
            StreamEvent::Handoff {
                entry_id,
                attempt_id,
                stream,
                result,
                at,
            } => {
                if let Some(sid) = stream {
                    register_entry_stream(&mut supervisor, &entry_id, sid);
                    if let statements::HandoffResult::AcceptedByTransport { sent_seq } = &result {
                        if *sent_seq != sid.0 && !supervisor.is_sent_witnessed(*sent_seq) {
                            let _ = said(
                                "registering what a handoff sent",
                                supervisor.register_sent_evidence(*sent_seq, sid),
                            );
                        }
                    }
                }
                let _ = said(
                    "recording a handoff",
                    supervisor.record_handoff(&receipt, attempt_id, stream, result, at),
                );
            }
            StreamEvent::Outcome {
                entry_id,
                attempt_id,
                stream,
                outcome,
                at,
            } => {
                if let (Some(sid), OutcomeKind::SettledByOrigin { ack_seq }) = (stream, &outcome) {
                    register_entry_stream(&mut supervisor, &entry_id, sid);
                    let _ = said(
                        "registering an acknowledgement",
                        supervisor.register_received_evidence(*ack_seq, sid),
                    );
                }
                let _ = said(
                    "recording an outcome",
                    supervisor.record_outcome(&receipt, attempt_id, outcome, at),
                );
            }
            StreamEvent::GraphDeltas {
                entry_id,
                stream_id,
                source_seq,
                deltas,
                at,
            } => {
                register_entry_stream(&mut supervisor, &entry_id, stream_id);
                if said(
                    "registering what was received while stopping",
                    supervisor.register_received_evidence(source_seq, stream_id),
                )
                .is_some()
                {
                    let _ = said(
                        "stating graph deltas while stopping",
                        supervisor.state_graph_deltas(&receipt, entry_id, source_seq, &deltas, at),
                    );
                }
            }
            StreamEvent::PageCursor {
                entry_id,
                stream_id,
                source_seq,
                next_target,
                at,
            } => {
                // Preserve the observed continuation cursor on tape for later resume, without
                // issuing any post-stop act or sending another wire request!
                register_entry_stream(&mut supervisor, &entry_id, stream_id);
                if said(
                    "registering what was received while stopping",
                    supervisor.register_received_evidence(source_seq, stream_id),
                )
                .is_some()
                {
                    let _ = said(
                        "stating a cursor while stopping",
                        supervisor.state_cursor(
                            &receipt,
                            entry_id,
                            source_seq,
                            Some(next_target),
                            at,
                        ),
                    );
                }
            }
            StreamEvent::TapeShut { .. } => {
                tape_shut_seen = true;
            }
            StreamEvent::Connected { .. }
            | StreamEvent::ConnectFailed { .. }
            | StreamEvent::Ended { .. } => {}
        }
    }

    let final_cut_next = match tape.close() {
        Ok(cut) => cut.next,
        Err(Shut::Closed | Shut::Failed(_) | Shut::Panicked) => {
            tape_shut_seen = true;
            supervisor.applied_cut()
        }
    };

    Ok(RecordSummary {
        stop_reason,
        final_cut_next,
        acts_issued: supervisor.attempts().len(),
        stopped_on_disk_floor,
        tape_shut_seen,
    })
}

/// Build declarative plain headers (`entry.request_headers`) plus orthogonal authentication
/// headers signed strictly from the entry's [`AuthSpec`] and environment variables inside the
/// credential boundary. Zero secrets ever appear in plans or on tape.
pub fn sign_headers_for_entry(
    entry: &PlanEntry,
    method: &str,
    host: &str,
    path: &str,
    wall_ns: u64,
) -> Result<Vec<wire::auth::Header>, String> {
    let mut headers = entry.validated_request_headers()?;
    let Some(auth) = &entry.auth else {
        return Ok(headers);
    };
    let signed = match auth {
        AuthSpec::TimestampMethodPath {
            key_id_env,
            secret_env,
            secret_path_env,
            key_header,
            timestamp_header,
            signature_header,
        } => {
            let key_id = std::env::var(key_id_env).map_err(|_| {
                format!(
                    "missing required auth env {key_id_env:?} for entry {:?}",
                    entry.id
                )
            })?;
            let secret = match std::env::var(secret_env) {
                Ok(val) if !val.trim().is_empty() => val,
                _ => match secret_path_env {
                    Some(path_env) => {
                        let path_val = std::env::var(path_env).map_err(|_| {
                            format!(
                                "missing auth secret env {secret_env:?} and path env {path_env:?} for entry {:?}",
                                entry.id
                            )
                        })?;
                        fs::read_to_string(&path_val).map_err(|err| {
                            format!(
                                "failed reading auth key file from {path_env:?} ({path_val:?}): {err}"
                            )
                        })?
                    }
                    None => {
                        return Err(format!(
                            "missing required auth secret env {secret_env:?} for entry {:?}",
                            entry.id
                        ));
                    }
                },
            };
            let signer = wire::sign::TimestampMethodPathSigner::new(key_id, &secret, &entry.id)
                .map_err(|err| err.to_string())?;
            let timestamp_ms = wall_ns / 1_000_000;
            signer
                .sign_custom_headers(
                    key_header,
                    timestamp_header,
                    signature_header,
                    "SIGNED",
                    method,
                    path,
                    timestamp_ms,
                )
                .map_err(|err| err.to_string())?
        }
        AuthSpec::JwtBearer {
            key_name_env,
            private_key_env,
        } => {
            let key_name = std::env::var(key_name_env).map_err(|_| {
                format!(
                    "missing required JWT key env {key_name_env:?} for entry {:?}",
                    entry.id
                )
            })?;
            let private_key = std::env::var(private_key_env).map_err(|_| {
                format!(
                    "missing required JWT private key env {private_key_env:?} for entry {:?}",
                    entry.id
                )
            })?;
            let signer = wire::sign::JwtBearerSigner::new(key_name, &private_key, &entry.id)
                .map_err(|err| err.to_string())?;
            let ttl_secs = match entry.grammar_param_u64("jwt_ttl_secs")? {
                Some(v) if v >= 1 => v,
                Some(other) => {
                    return Err(format!(
                        "entry {:?} grammar_params.jwt_ttl_secs must be >= 1, got {other}",
                        entry.id
                    ));
                }
                None => 120,
            };
            let now_secs = wall_ns / 1_000_000_000;
            let header = signer
                .sign_rest_header(method, host, path, now_secs, ttl_secs)
                .map_err(|err| err.to_string())?;
            vec![header]
        }
    };
    headers.extend(signed);
    Ok(headers)
}

fn register_entry_stream(
    supervisor: &mut Supervisor,
    entry_id: &str,
    stream_id: tape::record::StreamId,
) {
    if let Some(entry) = supervisor.entry_by_id(entry_id) {
        let origin = entry.origin.clone();
        let channel = entry.channel.clone();
        supervisor.register_opened_stream(stream_id, origin, channel);
    }
}

pub(crate) fn ftp_remote_path(entry: &PlanEntry) -> String {
    let stripped = match entry.endpoint.strip_prefix("ftp://") {
        Some(rest) => rest,
        None => entry.endpoint.as_str(),
    };
    match stripped.find('/') {
        Some(idx) => stripped[idx..].to_owned(),
        None => "/".to_owned(),
    }
}

pub(crate) fn split_endpoint_host_and_target(entry: &PlanEntry) -> (String, String) {
    split_url_host_and_target(&entry.endpoint, &entry.server_name)
}

pub(crate) fn split_url_host_and_target(url: &str, fallback_host: &str) -> (String, String) {
    let stripped = match url
        .strip_prefix("wss://")
        .or_else(|| url.strip_prefix("https://"))
    {
        Some(rest) => rest,
        None => url,
    };
    match stripped.find('/') {
        Some(idx) => (stripped[..idx].to_owned(), stripped[idx..].to_owned()),
        None => (fallback_host.to_owned(), "/".to_owned()),
    }
}

/// Canonical default read-only capture plan holding the currently configured venues and public
/// authoritative sources on this host's measured rolling budget (`2026-12-07-capture.md` §§3.4,
/// 3.10; `2026-12-07-chosen-leg-set.md`). Any additional lawful venue or source enters as plan
/// entries on the same mechanism.
///
/// Every hash modulus lies on ONE strict divisibility chain `[1, 20, 40, 200, 2000, 10000]`.
/// A REST entry's `channel` is its endpoint (the venue and the path its replies come from), so
/// each reply is recorded under the name of what was asked; a streaming entry's is its
/// `rust/codec` grammar identifier.
///
/// Each account is read as its keeper states it, read-only. Polymarket US: the balance, the
/// positions and the open orders each minute, the activities paged to the page that says `eof`
/// each quarter hour, and the private stream's balance, order and position updates as they
/// happen. Kalshi: the balance each minute, the orders, fills, positions and settlements each
/// quarter hour, paged until the reply states an empty cursor, and the stream's fills, orders
/// and positions. In each venue the balance entry comes first, so a balance read precedes
/// each sweep of the history.
pub fn default_plan() -> CapturePlan {
    let kalshi_auth = Some(AuthSpec::TimestampMethodPath {
        key_id_env: "KALSHI_API_KEY_ID".to_owned(),
        secret_env: "KALSHI_PRIVATE_KEY".to_owned(),
        secret_path_env: Some("KALSHI_PRIVATE_KEY_PATH".to_owned()),
        key_header: "KALSHI-ACCESS-KEY".to_owned(),
        timestamp_header: "KALSHI-ACCESS-TIMESTAMP".to_owned(),
        signature_header: "KALSHI-ACCESS-SIGNATURE".to_owned(),
    });
    let pmus_auth = Some(AuthSpec::TimestampMethodPath {
        key_id_env: "PMUS_API_KEY_ID".to_owned(),
        secret_env: "PMUS_SECRET_KEY".to_owned(),
        secret_path_env: None,
        key_header: "X-PM-Access-Key".to_owned(),
        timestamp_header: "X-PM-Timestamp".to_owned(),
        signature_header: "X-PM-Signature".to_owned(),
    });
    let pmus_account_read =
        |id: &str, channel: &str, target: &str, form: StreamForm, refresh_secs: u64| PlanEntry {
            id: id.to_owned(),
            origin: "polymarket-us".to_owned(),
            channel: channel.to_owned(),
            form,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://api.polymarket.us{target}"),
            connect_addr: "api.polymarket.us:443".to_owned(),
            server_name: "api.polymarket.us".to_owned(),
            allowance_key: "pmus_rest".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "pmus-read".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 30_000,
            refresh_every_secs: Some(refresh_secs),
            max_subjects_per_connection: None,
            auth: pmus_auth.clone(),
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        };
    let pmus_account_stream = |id: &str, feed: &str| PlanEntry {
        id: id.to_owned(),
        origin: "polymarket-us".to_owned(),
        channel: codec::pmus_ws_retail::GRAMMAR_PRIVATE.to_owned(),
        form: StreamForm::Unnumbered,
        transport: TransportKind::WebSocketTls,
        endpoint: "wss://api.polymarket.us/v1/ws/private".to_owned(),
        connect_addr: "api.polymarket.us:443".to_owned(),
        server_name: "api.polymarket.us".to_owned(),
        allowance_key: "pmus_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "pmus-read".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 60_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: pmus_auth.clone(),
        feed: Some(feed.to_owned()),
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    };
    let coinbase_account_read =
        |id: &str, channel: &str, target: &str, form: StreamForm, refresh_secs: u64| PlanEntry {
            id: id.to_owned(),
            origin: "coinbase".to_owned(),
            channel: channel.to_owned(),
            form,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://api.coinbase.com{target}"),
            connect_addr: "api.coinbase.com:443".to_owned(),
            server_name: "api.coinbase.com".to_owned(),
            allowance_key: "coinbase_rest".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "coinbase-read".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 30_000,
            refresh_every_secs: Some(refresh_secs),
            max_subjects_per_connection: None,
            auth: Some(AuthSpec::JwtBearer {
                key_name_env: "COINBASE_API_NAME".to_owned(),
                private_key_env: "COINBASE_PRIVATE_KEY".to_owned(),
            }),
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        };
    // A public source read with no key: one document, read again at its interval.
    let public_source = |id: &str,
                         origin: &str,
                         channel: &str,
                         host: &str,
                         target: &str,
                         refresh_secs: u64| PlanEntry {
        id: id.to_owned(),
        origin: origin.to_owned(),
        channel: channel.to_owned(),
        form: StreamForm::Document,
        transport: TransportKind::Http1Tls,
        endpoint: format!("https://{host}{target}"),
        connect_addr: format!("{host}:443"),
        server_name: host.to_owned(),
        allowance_key: "public_catalog".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "public".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 30_000,
        refresh_every_secs: Some(refresh_secs),
        max_subjects_per_connection: None,
        auth: None,
        feed: None,
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        // api.weather.gov refuses a request that names no client.
        request_headers: BTreeMap::from([("User-Agent".to_owned(), "semarb-capture".to_owned())]),
        grammar_params: BTreeMap::new(),
    };
    let kalshi_account_read =
        |id: &str, channel: &str, target: &str, form: StreamForm, refresh_secs: u64| PlanEntry {
            id: id.to_owned(),
            origin: "kalshi".to_owned(),
            channel: channel.to_owned(),
            form,
            transport: TransportKind::Http1Tls,
            endpoint: format!("https://api.elections.kalshi.com{target}"),
            connect_addr: "api.elections.kalshi.com:443".to_owned(),
            server_name: "api.elections.kalshi.com".to_owned(),
            allowance_key: "kalshi_rest".to_owned(),
            authority: EntryAuthority::ReadOnly {
                account: "kalshi-read".to_owned(),
            },
            root_rule: RootRule::Whole,
            silence_timeout_ms: 30_000,
            refresh_every_secs: Some(refresh_secs),
            max_subjects_per_connection: None,
            auth: kalshi_auth.clone(),
            feed: None,
            initial_subjects: Vec::new(),
            subscription_mode: SubscriptionMode::WholeChannel,
            subprotocol: None,
            request_headers: BTreeMap::new(),
            grammar_params: BTreeMap::new(),
        };
    let kalshi_account_stream = |id: &str, feed: &str| PlanEntry {
        id: id.to_owned(),
        origin: "kalshi".to_owned(),
        channel: codec::kalshi_ws_v2::GRAMMAR.to_owned(),
        form: StreamForm::NumberedPerSubscription,
        transport: TransportKind::WebSocketTls,
        endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
        connect_addr: "api.elections.kalshi.com:443".to_owned(),
        server_name: "api.elections.kalshi.com".to_owned(),
        allowance_key: "kalshi_ws".to_owned(),
        authority: EntryAuthority::ReadOnly {
            account: "kalshi-read".to_owned(),
        },
        root_rule: RootRule::Whole,
        silence_timeout_ms: 35_000,
        refresh_every_secs: None,
        max_subjects_per_connection: None,
        auth: kalshi_auth.clone(),
        feed: Some(feed.to_owned()),
        initial_subjects: Vec::new(),
        subscription_mode: SubscriptionMode::WholeChannel,
        subprotocol: None,
        request_headers: BTreeMap::new(),
        grammar_params: BTreeMap::new(),
    };
    CapturePlan {
        plan_version: 1,
        rows_version: "2026-12-07-canonical-v4".to_owned(),
        divisibility_chain: vec![1, 20, 40, 200, 2_000, 10_000],
        tape: PlanTapeSettings {
            level: 3,
            segment_bytes: 64 * 1024 * 1024,
            mark_every_ms: 2_000,
            hold_bytes: 64 * 1024 * 1024,
        },
        disk_guard: DiskGuard {
            free_floor_bytes: 600 * 1024 * 1024,
            margin_bytes: 200 * 1024 * 1024,
            check_every_ms: 5_000,
        },
        transport_config: TransportConfig::default(),
        allowances: vec![
            AllowanceSpec {
                key: "kalshi_ws".to_owned(),
                max_concurrent: 200,
                max_per_window: 1_000,
                window_ms: 60_000,
            },
            AllowanceSpec {
                key: "kalshi_rest".to_owned(),
                max_concurrent: 8,
                max_per_window: 20,
                window_ms: 1_000,
            },
            AllowanceSpec {
                key: "pmus_ws".to_owned(),
                max_concurrent: 20,
                max_per_window: 300,
                window_ms: 60_000,
            },
            AllowanceSpec {
                key: "pmus_rest".to_owned(),
                max_concurrent: 8,
                max_per_window: 20,
                window_ms: 1_000,
            },
            AllowanceSpec {
                key: "ibkr_tws_lines".to_owned(),
                max_concurrent: 100,
                max_per_window: 50,
                window_ms: 1_000,
            },
            AllowanceSpec {
                key: "ibkr_tws_depth".to_owned(),
                max_concurrent: 3,
                max_per_window: 10,
                window_ms: 60_000,
            },
            AllowanceSpec {
                key: "coinbase_ws".to_owned(),
                max_concurrent: 20,
                max_per_window: 200,
                window_ms: 60_000,
            },
            AllowanceSpec {
                key: "coinbase_rest".to_owned(),
                max_concurrent: 8,
                max_per_window: 15,
                window_ms: 1_000,
            },
            AllowanceSpec {
                key: "public_catalog".to_owned(),
                max_concurrent: 4,
                max_per_window: 20,
                window_ms: 60_000,
            },
            AllowanceSpec {
                key: "ntp_udp".to_owned(),
                max_concurrent: 2,
                max_per_window: 10,
                window_ms: 60_000,
            },
        ],
        entries: vec![
            // --- Kalshi ---
            PlanEntry {
                id: "kalshi_ws_core".to_owned(),
                origin: "kalshi".to_owned(),
                channel: codec::kalshi_ws_v2::GRAMMAR.to_owned(),
                form: StreamForm::NumberedPerSubscription,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 35_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: kalshi_auth.clone(),
                feed: Some("market_lifecycle_v2".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "kalshi_ws_trade".to_owned(),
                origin: "kalshi".to_owned(),
                channel: codec::kalshi_ws_v2::GRAMMAR.to_owned(),
                form: StreamForm::NumberedPerSubscription,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 35_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: kalshi_auth.clone(),
                feed: Some("trade".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "kalshi_ws_ob_cohort".to_owned(),
                origin: "kalshi".to_owned(),
                channel: "kalshi/trade-api/ws/v2;use_yes_price=true".to_owned(),
                form: StreamForm::NumberedPerSubscription,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::HashMod {
                    key_domain: "kalshi.event_ticker".to_owned(),
                    modulus: 40,
                    remainder: 0,
                },
                silence_timeout_ms: 35_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(25_000),
                auth: kalshi_auth.clone(),
                feed: Some("orderbook_delta".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::SubjectScoped,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([
                    ("update_interval_ms".to_owned(), serde_json::json!(100)),
                    ("use_yes_price".to_owned(), serde_json::json!(true)),
                ]),
            },
            PlanEntry {
                id: "kalshi_ws_mve_lifecycle".to_owned(),
                origin: "kalshi".to_owned(),
                channel: codec::kalshi_ws_v2::GRAMMAR.to_owned(),
                form: StreamForm::NumberedPerSubscription,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::HashMod {
                    key_domain: "kalshi.market_ticker".to_owned(),
                    modulus: 20,
                    remainder: 0,
                },
                silence_timeout_ms: 35_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: kalshi_auth.clone(),
                feed: Some("multivariate_market_lifecycle".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "kalshi_ws_communications".to_owned(),
                origin: "kalshi".to_owned(),
                channel: codec::kalshi_ws_v2::GRAMMAR.to_owned(),
                form: StreamForm::NumberedPerSubscription,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.elections.kalshi.com/trade-api/ws/v2".to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::OriginSharded {
                    shard_factor: 100,
                    shard_key: 0,
                },
                silence_timeout_ms: 35_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: kalshi_auth.clone(),
                feed: Some("communications".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "kalshi_rest_catalog".to_owned(),
                origin: "kalshi".to_owned(),
                channel: "kalshi/trade-api/v2/markets".to_owned(),
                form: StreamForm::PagedRead,
                transport: TransportKind::Http1Tls,
                // The markets that are open: without `status`, the read returns every market
                // Kalshi holds (886 pages and 3.8 GB on 8 December).
                endpoint: "https://api.elections.kalshi.com/trade-api/v2/markets?status=open&limit=1000"
                    .to_owned(),
                connect_addr: "api.elections.kalshi.com:443".to_owned(),
                server_name: "api.elections.kalshi.com".to_owned(),
                allowance_key: "kalshi_rest".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "kalshi-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(21_600),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            kalshi_account_read(
                "kalshi_rest_portfolio_balance",
                "kalshi/trade-api/v2/portfolio/balance",
                "/trade-api/v2/portfolio/balance",
                StreamForm::Document,
                60,
            ),
            kalshi_account_read(
                "kalshi_rest_portfolio_orders",
                "kalshi/trade-api/v2/portfolio/orders",
                "/trade-api/v2/portfolio/orders?limit=100",
                StreamForm::PagedRead,
                900,
            ),
            kalshi_account_read(
                "kalshi_rest_portfolio_fills",
                "kalshi/trade-api/v2/portfolio/fills",
                "/trade-api/v2/portfolio/fills?limit=100",
                StreamForm::PagedRead,
                900,
            ),
            kalshi_account_read(
                "kalshi_rest_portfolio_positions",
                "kalshi/trade-api/v2/portfolio/positions",
                "/trade-api/v2/portfolio/positions?limit=100",
                StreamForm::PagedRead,
                900,
            ),
            kalshi_account_read(
                "kalshi_rest_portfolio_settlements",
                "kalshi/trade-api/v2/portfolio/settlements",
                "/trade-api/v2/portfolio/settlements?limit=100",
                StreamForm::PagedRead,
                900,
            ),
            kalshi_account_stream("kalshi_ws_fill", "fill"),
            kalshi_account_stream("kalshi_ws_user_orders", "user_orders"),
            kalshi_account_stream("kalshi_ws_market_positions", "market_positions"),
            // --- Polymarket US ---
            PlanEntry {
                id: "pmus_ws_markets_trades".to_owned(),
                origin: "polymarket-us".to_owned(),
                channel: codec::pmus_ws_retail::GRAMMAR_MARKETS.to_owned(),
                form: StreamForm::Unnumbered,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.polymarket.us/v1/ws/markets".to_owned(),
                connect_addr: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                allowance_key: "pmus_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "pmus-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: pmus_auth.clone(),
                feed: Some("trades".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "pmus_ws_private_rfq".to_owned(),
                origin: "polymarket-us".to_owned(),
                channel: codec::pmus_ws_retail::GRAMMAR_PRIVATE.to_owned(),
                form: StreamForm::Unnumbered,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.polymarket.us/v1/ws/private".to_owned(),
                connect_addr: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                allowance_key: "pmus_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "pmus-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: pmus_auth.clone(),
                feed: Some("rfq".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "pmus_ws_combo_uniform_sample".to_owned(),
                origin: "polymarket-us".to_owned(),
                channel: codec::pmus_ws_retail::GRAMMAR_MARKETS.to_owned(),
                form: StreamForm::Unnumbered,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.polymarket.us/v1/ws/markets".to_owned(),
                connect_addr: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                allowance_key: "pmus_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "pmus-read".to_owned(),
                },
                root_rule: RootRule::HashMod {
                    key_domain: "pmus.combo_symbol".to_owned(),
                    modulus: 2_000,
                    remainder: 0,
                },
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(100),
                auth: pmus_auth.clone(),
                feed: Some("books".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::SubjectScoped,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([(
                    "responses_debounced".to_owned(),
                    serde_json::json!(true),
                )]),
            },
            PlanEntry {
                id: "pmus_ws_chosen_leg_set".to_owned(),
                origin: "polymarket-us".to_owned(),
                channel: codec::pmus_ws_retail::GRAMMAR_MARKETS.to_owned(),
                form: StreamForm::Unnumbered,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://api.polymarket.us/v1/ws/markets".to_owned(),
                connect_addr: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                allowance_key: "pmus_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "pmus-read".to_owned(),
                },
                root_rule: RootRule::ChosenLegSet {
                    size_k: 1_000,
                    lookback_secs: 3_600,
                    cadence_secs: 900,
                    signal: ChosenSetSignal::PrintsOnly,
                },
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(100),
                auth: pmus_auth.clone(),
                feed: Some("books".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::SubjectScoped,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([(
                    "responses_debounced".to_owned(),
                    serde_json::json!(true),
                )]),
            },
            pmus_account_read(
                "pmus_rest_account_balances",
                "pmus/v1/account/balances",
                "/v1/account/balances",
                StreamForm::Document,
                60,
            ),
            pmus_account_read(
                "pmus_rest_portfolio_activities",
                "pmus/v1/portfolio/activities",
                "/v1/portfolio/activities?limit=100",
                StreamForm::PagedRead,
                900,
            ),
            pmus_account_read(
                "pmus_rest_portfolio_positions",
                "pmus/v1/portfolio/positions",
                "/v1/portfolio/positions",
                StreamForm::Document,
                60,
            ),
            pmus_account_read(
                "pmus_rest_orders_open",
                "pmus/v1/orders/open",
                "/v1/orders/open",
                StreamForm::Document,
                60,
            ),
            pmus_account_stream("pmus_ws_private_account_balance", "account_balance"),
            pmus_account_stream("pmus_ws_private_order", "order"),
            pmus_account_stream("pmus_ws_private_position", "position"),
            PlanEntry {
                id: "pmus_rest_markets".to_owned(),
                origin: "polymarket-us".to_owned(),
                channel: "pmus/v1/markets".to_owned(),
                form: StreamForm::PagedRead,
                transport: TransportKind::Http1Tls,
                endpoint: "https://api.polymarket.us/v1/markets?closed=false&limit=100".to_owned(),
                connect_addr: "api.polymarket.us:443".to_owned(),
                server_name: "api.polymarket.us".to_owned(),
                allowance_key: "pmus_rest".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "pmus-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(21_600),
                max_subjects_per_connection: None,
                auth: pmus_auth.clone(),
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            // --- IBKR (Multi-Asset Read-Only + Public ForecastEx S3 & CME FTP) ---
            PlanEntry {
                id: "ibkr_tws_l1".to_owned(),
                origin: "ibkr".to_owned(),
                channel: codec::ibkr_tws::GRAMMAR.to_owned(),
                form: StreamForm::RequestScopedCallbacks,
                transport: TransportKind::TwsTcp,
                endpoint: "tws://127.0.0.1:4001".to_owned(),
                connect_addr: "127.0.0.1:4001".to_owned(),
                server_name: "127.0.0.1".to_owned(),
                allowance_key: "ibkr_tws_lines".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "DUR416015".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(90),
                auth: None,
                feed: Some("start_api".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([
                    ("client_id".to_owned(), serde_json::json!(11)),
                    (
                        "version_range".to_owned(),
                        serde_json::json!("v226..228 +PACEAPI"),
                    ),
                ]),
            },
            PlanEntry {
                id: "ibkr_tws_l2_rotator".to_owned(),
                origin: "ibkr".to_owned(),
                channel: codec::ibkr_tws::GRAMMAR.to_owned(),
                form: StreamForm::RequestScopedCallbacks,
                transport: TransportKind::TwsTcp,
                endpoint: "tws://127.0.0.1:4001".to_owned(),
                connect_addr: "127.0.0.1:4001".to_owned(),
                server_name: "127.0.0.1".to_owned(),
                allowance_key: "ibkr_tws_depth".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "DUR416015".to_owned(),
                },
                root_rule: RootRule::RotatingSlots {
                    max_slots: 3,
                    dwell_secs: 60,
                },
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(3),
                auth: None,
                feed: Some("start_api".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([
                    ("client_id".to_owned(), serde_json::json!(12)),
                    (
                        "version_range".to_owned(),
                        serde_json::json!("v226..228 +PACEAPI"),
                    ),
                    ("depth_rows".to_owned(), serde_json::json!(10)),
                ]),
            },
            // The brokerage account as IBKR states it, read-only: the summary of the accounts
            // the session manages, the positions and the executions.
            PlanEntry {
                id: "ibkr_tws_account".to_owned(),
                origin: "ibkr".to_owned(),
                channel: codec::ibkr_tws::GRAMMAR.to_owned(),
                form: StreamForm::RequestScopedCallbacks,
                transport: TransportKind::TwsTcp,
                endpoint: "tws://127.0.0.1:4001".to_owned(),
                connect_addr: "127.0.0.1:4001".to_owned(),
                server_name: "127.0.0.1".to_owned(),
                allowance_key: "ibkr_tws_lines".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "ibkr-read".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 60_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: None,
                feed: Some("account".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::from([
                    ("client_id".to_owned(), serde_json::json!(13)),
                    (
                        "version_range".to_owned(),
                        serde_json::json!("v226..228 +PACEAPI"),
                    ),
                ]),
            },
            PlanEntry {
                id: "forecastex_s3_catalog".to_owned(),
                origin: "forecastex".to_owned(),
                channel: codec::catalog_sources::GRAMMAR_FORECASTEX_S3.to_owned(),
                form: StreamForm::Document,
                transport: TransportKind::Http1Tls,
                endpoint:
                    "https://forecastex-public-data.s3.amazonaws.com/?list-type=2&prefix=prices/"
                        .to_owned(),
                connect_addr: "forecastex-public-data.s3.amazonaws.com:443".to_owned(),
                server_name: "forecastex-public-data.s3.amazonaws.com".to_owned(),
                allowance_key: "public_catalog".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(43_200),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "cme_ftp_event_contracts".to_owned(),
                origin: "cme".to_owned(),
                channel: codec::catalog_sources::GRAMMAR_CME_FTP.to_owned(),
                form: StreamForm::Document,
                transport: TransportKind::FtpPassive,
                endpoint: "ftp://ftp.cmegroup.com/fprf/csv/".to_owned(),
                connect_addr: "ftp.cmegroup.com:21".to_owned(),
                server_name: "ftp.cmegroup.com".to_owned(),
                allowance_key: "public_catalog".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "anonymous".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(86_400),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            // --- Coinbase Advanced (CDE Regulated Futures + USD Spot) ---
            PlanEntry {
                id: "coinbase_ws_cde_and_spot_batch".to_owned(),
                origin: "coinbase".to_owned(),
                channel: codec::coinbase_ws_advanced::GRAMMAR_PUBLIC.to_owned(),
                form: StreamForm::NumberedPerConnection,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://advanced-trade-ws.coinbase.com/".to_owned(),
                connect_addr: "advanced-trade-ws.coinbase.com:443".to_owned(),
                server_name: "advanced-trade-ws.coinbase.com".to_owned(),
                allowance_key: "coinbase_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "coinbase-public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 15_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: None,
                feed: Some("heartbeats".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "coinbase_ws_ticker_batch".to_owned(),
                origin: "coinbase".to_owned(),
                channel: codec::coinbase_ws_advanced::GRAMMAR_PUBLIC.to_owned(),
                form: StreamForm::NumberedPerConnection,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://advanced-trade-ws.coinbase.com/".to_owned(),
                connect_addr: "advanced-trade-ws.coinbase.com:443".to_owned(),
                server_name: "advanced-trade-ws.coinbase.com".to_owned(),
                allowance_key: "coinbase_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "coinbase-public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 15_000,
                refresh_every_secs: None,
                max_subjects_per_connection: None,
                auth: None,
                feed: Some("ticker_batch".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::SubjectScoped,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "coinbase_ws_l2_cohort".to_owned(),
                origin: "coinbase".to_owned(),
                channel: codec::coinbase_ws_advanced::GRAMMAR_PUBLIC.to_owned(),
                form: StreamForm::NumberedPerConnection,
                transport: TransportKind::WebSocketTls,
                endpoint: "wss://advanced-trade-ws.coinbase.com/".to_owned(),
                connect_addr: "advanced-trade-ws.coinbase.com:443".to_owned(),
                server_name: "advanced-trade-ws.coinbase.com".to_owned(),
                allowance_key: "coinbase_ws".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "coinbase-public".to_owned(),
                },
                root_rule: RootRule::HashMod {
                    key_domain: "coinbase.product_id".to_owned(),
                    modulus: 20,
                    remainder: 0,
                },
                silence_timeout_ms: 15_000,
                refresh_every_secs: None,
                max_subjects_per_connection: Some(25),
                auth: None,
                feed: Some("level2".to_owned()),
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::SubjectScoped,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "coinbase_rest_products".to_owned(),
                origin: "coinbase".to_owned(),
                channel: "coinbase/api/v3/brokerage/market/products".to_owned(),
                form: StreamForm::PagedRead,
                transport: TransportKind::Http1Tls,
                endpoint: "https://api.coinbase.com/api/v3/brokerage/market/products?limit=1000"
                    .to_owned(),
                connect_addr: "api.coinbase.com:443".to_owned(),
                server_name: "api.coinbase.com".to_owned(),
                allowance_key: "coinbase_rest".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "coinbase-public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(21_600),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            PlanEntry {
                id: "coinbase_rest_futures".to_owned(),
                origin: "coinbase".to_owned(),
                channel: "coinbase/api/v3/brokerage/market/products".to_owned(),
                form: StreamForm::PagedRead,
                transport: TransportKind::Http1Tls,
                endpoint: "https://api.coinbase.com/api/v3/brokerage/market/products?product_type=FUTURE&limit=1000"
                    .to_owned(),
                connect_addr: "api.coinbase.com:443".to_owned(),
                server_name: "api.coinbase.com".to_owned(),
                allowance_key: "coinbase_rest".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "coinbase-public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 30_000,
                refresh_every_secs: Some(21_600),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            // The Coinbase account as its keeper states it, read-only.
            coinbase_account_read(
                "coinbase_rest_accounts",
                "coinbase/api/v3/brokerage/accounts",
                "/api/v3/brokerage/accounts?limit=250",
                StreamForm::PagedRead,
                300,
            ),
            coinbase_account_read(
                "coinbase_rest_cfm_balance_summary",
                "coinbase/api/v3/brokerage/cfm/balance_summary",
                "/api/v3/brokerage/cfm/balance_summary",
                StreamForm::Document,
                60,
            ),
            coinbase_account_read(
                "coinbase_rest_cfm_positions",
                "coinbase/api/v3/brokerage/cfm/positions",
                "/api/v3/brokerage/cfm/positions",
                StreamForm::Document,
                60,
            ),
            coinbase_account_read(
                "coinbase_rest_transaction_summary",
                "coinbase/api/v3/brokerage/transaction_summary",
                "/api/v3/brokerage/transaction_summary",
                StreamForm::Document,
                3_600,
            ),
            // --- Time Authority (NTPv4) ---
            PlanEntry {
                id: "ntp_cloudflare".to_owned(),
                origin: "time.cloudflare.com".to_owned(),
                channel: grammars::GRAMMAR_NTP_V4.to_owned(),
                form: StreamForm::Document,
                transport: TransportKind::NtpUdp,
                endpoint: "ntp://time.cloudflare.com:123".to_owned(),
                connect_addr: "time.cloudflare.com:123".to_owned(),
                server_name: "time.cloudflare.com".to_owned(),
                allowance_key: "ntp_udp".to_owned(),
                authority: EntryAuthority::ReadOnly {
                    account: "public".to_owned(),
                },
                root_rule: RootRule::Whole,
                silence_timeout_ms: 5_000,
                refresh_every_secs: Some(300),
                max_subjects_per_connection: None,
                auth: None,
                feed: None,
                initial_subjects: Vec::new(),
                subscription_mode: SubscriptionMode::WholeChannel,
                subprotocol: None,
                request_headers: BTreeMap::new(),
                grammar_params: BTreeMap::new(),
            },
            // --- Primary sources that need no key: the instances a row describes today ---
            public_source(
                "nws_knyc_observation",
                "nws",
                "nws/api/stations/{station_id}/observations/latest",
                "api.weather.gov",
                "/stations/KNYC/observations/latest",
                300,
            ),
            public_source(
                "bls_cpi_u_latest",
                "bls",
                "bls/api_v2/timeseries/data/{series_id}",
                "api.bls.gov",
                "/publicAPI/v2/timeseries/data/CUSR0000SA0?latest=true",
                3_600,
            ),
            // SEC EDGAR asks each client to name itself and a contact (its fair-access rule).
            PlanEntry {
                request_headers: BTreeMap::from([(
                    "User-Agent".to_owned(),
                    "semarb owassmer1@gmail.com".to_owned(),
                )]),
                ..public_source(
                    "sec_edgar_aapl_assets",
                    "sec_edgar",
                    "sec/edgar/xbrl/companyconcept/{cik}/{taxonomy}/{tag}",
                    "data.sec.gov",
                    "/api/xbrl/companyconcept/CIK0000320193/us-gaap/Assets.json",
                    86_400,
                )
            },
        ],
    }
}

// --- CLI Entrypoints -----------------------------------------------------------------------------

pub fn cli_print_default_plan() -> ExitCode {
    let plan = default_plan();
    match plan.canonical_bytes_and_digest() {
        Ok((bytes, _digest)) => match String::from_utf8(bytes) {
            Ok(text) => {
                println!("{text}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("utf8 error: {err}");
                ExitCode::from(1)
            }
        },
        Err(err) => {
            eprintln!("{err}");
            ExitCode::from(1)
        }
    }
}

pub fn cli_check_plan(path: &Path) -> ExitCode {
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(err) => {
            eprintln!("{}: {err}", path.display());
            return ExitCode::from(2);
        }
    };
    match CapturePlan::parse_json(&bytes) {
        Ok((plan, digest)) => {
            if let Err(err) = grammars::validate_plan_grammars(&plan) {
                eprintln!("{}: invalid plan grammars: {err}", path.display());
                return ExitCode::from(1);
            }
            println!(
                "valid plan v{} | rows={} | entries={} | allowances={} | chain={:?} | digest={digest}",
                plan.plan_version,
                plan.rows_version,
                plan.entries.len(),
                plan.allowances.len(),
                plan.divisibility_chain
            );
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{}: {err}", path.display());
            ExitCode::from(1)
        }
    }
}

pub fn cli_verify_replay(tape_dir: &Path) -> ExitCode {
    let factory = |plan: &CapturePlan| -> Box<dyn AcquisitionPolicy> {
        Box::new(PlanPolicy::new(plan.clone()))
    };
    match replay_verify_with_policy_factory(tape_dir, &factory) {
        Ok(report) => {
            println!(
                "replay {}: records={} acts_checked={} required_triggers_checked={} mismatches={}",
                tape_dir.display(),
                report.records_read,
                report.acts_checked,
                report.required_triggers_checked,
                report.mismatches.len()
            );
            for mismatch in &report.mismatches {
                eprintln!("  mismatch: {mismatch:?}");
            }
            if report.mismatches.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            eprintln!("replay {}: {err}", tape_dir.display());
            ExitCode::from(1)
        }
    }
}

pub fn cli_record(plan_path: &Path, tape_dir: &Path, seconds: Option<u64>) -> ExitCode {
    let bytes = match fs::read(plan_path) {
        Ok(b) => b,
        Err(err) => {
            eprintln!("{}: {err}", plan_path.display());
            return ExitCode::from(2);
        }
    };
    let (plan, digest) = match CapturePlan::parse_json(&bytes) {
        Ok(pair) => pair,
        Err(err) => {
            eprintln!("{}: {err}", plan_path.display());
            return ExitCode::from(2);
        }
    };
    let mut runtime = match RecordRuntime::live() {
        Ok(rt) => rt,
        Err(err) => {
            eprintln!("runtime init: {err}");
            return ExitCode::from(1);
        }
    };
    runtime.max_duration = seconds.map(Duration::from_secs);
    match run_record_session(plan, bytes, digest, tape_dir, runtime) {
        Ok(summary) => {
            println!(
                "desk record stopped ({}) | cut={} | acts={} | disk_floor={} | tape_shut={}",
                summary.stop_reason,
                summary.final_cut_next.0,
                summary.acts_issued,
                summary.stopped_on_disk_floor,
                summary.tape_shut_seen
            );
            if summary.tape_shut_seen {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(err) => {
            eprintln!("desk record failed: {err}");
            ExitCode::from(1)
        }
    }
}
