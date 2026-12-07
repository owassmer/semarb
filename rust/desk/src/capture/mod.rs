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

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use tape::receipt::{self, Clock, Receipt, Shut};
use tape::record::{Seq, Stamp};
use wire::tls::TrustStore;

use crate::capture::host_disk::check_disk_guard;
use crate::capture::plan::{
    AllowanceSpec, AuthSpec, CapturePlan, ChosenSetSignal, DiskGuard, EntryAuthority, PlanEntry,
    PlanTapeSettings, RootRule, StreamForm, TransportKind,
};
use crate::capture::statements::{
    ActIntent, HostDiskDecision, HostReadingStatement, IssuedAuthority, OutcomeKind, Trigger,
};
use crate::capture::stream_runner::{
    run_ftp_read, run_http1_read, run_ntp_read, run_tws_stream, run_ws_stream, FrameProjector,
    Http1ReadErr, StreamCommand, StreamEvent, TwsStreamConfig, WsStreamConfig,
};
use crate::capture::supervisor::{
    replay_verify_with_policy_factory, AcquisitionPolicy, IssueOutcome, ProposedAct, RecordingView,
    StateView, Supervisor, SupervisorError,
};
use crate::this_run;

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

fn feed_requires_subjects(feed: &str) -> bool {
    matches!(
        feed,
        "orderbook_delta"
            | "books"
            | "level2"
            | "ticker"
            | "ticker_batch"
            | "market_trades"
            | "mkt_data"
            | "mkt_depth"
    )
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
                    let ready_to_sub = match entry.feed.as_deref() {
                        Some(feed) if feed_requires_subjects(feed) => !subjects.is_empty(),
                        Some(_) => true,
                        None => !subjects.is_empty(),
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
                    let ready_to_sub = match entry.feed.as_deref() {
                        Some(feed) if feed_requires_subjects(feed) => !subjects.is_empty(),
                        Some(_) => true,
                        None => !subjects.is_empty(),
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

struct LiveStreamHandle {
    tx: Sender<StreamCommand>,
    wake: wire::poll::WakeHandle,
    join: Option<JoinHandle<()>>,
}

/// Run a full `desk record` session for `plan` into `tape_dir` using `runtime`.
///
/// Guarantees:
/// 1. States `capture/plan` and syncs durably before any socket opens.
/// 2. Checks the host volume disk floor (`capture/host`) before startup and periodically.
/// 3. Runs the single supervisor loop: every act is stated and synced (`receipt.sync()`) BEFORE
///    its transport command leaves on the stream thread.
/// 4. On disk floor trigger, `max_duration`, or storage `Shut`, wakes every stream thread to close
///    with `Why::Desk`, joins every thread, and closes the `Tape` with its final durable mark.
pub fn run_record_session(
    plan: CapturePlan,
    plan_bytes: Vec<u8>,
    plan_digest: tape::record::Digest,
    tape_dir: &Path,
    runtime: RecordRuntime,
) -> Result<RecordSummary, SupervisorError> {
    plan.validate()?;
    // Preflight grammar resolution for every entry BEFORE opening the tape or any socket so an
    // unregistered channel fails immediately with zero side effects.
    for entry in &plan.entries {
        if let Err(reason) = (runtime.projector_factory)(entry) {
            return Err(SupervisorError::Plan(plan::PlanError(reason)));
        }
    }
    // Acquire the tape writer lock FIRST so recovery is strictly bound under the exclusive lock
    // to the exact committed predecessor cut (`predecessor_cut = receipt.run().0`).
    let run_id = this_run::run()
        .map_err(|err| SupervisorError::Directory(tape::directory::Error::Io(err)))?;
    let settings = plan.tape.to_receipt_settings(0);
    let (tape, _feeds) = receipt::open(tape_dir, &settings, run_id, runtime.clock.clone())?;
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

    // Check host volume free space immediately before opening any socket.
    let initial_disk = (runtime.disk_probe)(tape_dir, &plan.disk_guard)
        .map_err(|err| SupervisorError::Directory(tape::directory::Error::Io(err)))?;
    let initial_stop = initial_disk.decision == HostDiskDecision::StopNearFloor;
    let initial_disk_at = (runtime.clock)();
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
    let mut live_streams: BTreeMap<String, LiveStreamHandle> = BTreeMap::new();
    let mut oneshot_workers: Vec<JoinHandle<()>> = Vec::new();

    // Launch all startup entries through the supervisor's durable act-before-bytes path.
    for _ in 0..plan.entries.len() {
        let clock_now = (runtime.clock)();
        match supervisor.evaluate_and_issue(&receipt, &policy, Trigger::Startup, clock_now)? {
            None => break,
            Some(IssueOutcome::RefusedLocalCapability { .. }) => continue,
            Some(IssueOutcome::Issued {
                attempt_id, intent, ..
            }) => {
                spawn_for_intent(
                    &plan,
                    attempt_id,
                    &intent,
                    &receipt,
                    &runtime,
                    &ev_tx,
                    &mut live_streams,
                    &mut oneshot_workers,
                );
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
    // periodic timer ticks, and disk guard.
    loop {
        if let Some(max_dur) = runtime.max_duration {
            if started.elapsed() >= max_dur {
                stop_reason = "max_duration_elapsed".to_owned();
                let _ = supervisor.evaluate_and_issue(
                    &receipt,
                    &policy,
                    Trigger::Shutdown,
                    (runtime.clock)(),
                );
                break;
            }
        }

        if last_disk_check.elapsed() >= disk_every {
            last_disk_check = Instant::now();
            match (runtime.disk_probe)(tape_dir, &plan.disk_guard) {
                Ok(reading) => {
                    let near_floor = reading.decision == HostDiskDecision::StopNearFloor;
                    let disk_at = (runtime.clock)();
                    if let Err(SupervisorError::Tape(shut)) =
                        supervisor.state_host_reading(&receipt, reading, disk_at)
                    {
                        stop_reason = format!("tape_shut: {shut}");
                        tape_shut_seen = true;
                        break;
                    }
                    if near_floor {
                        stopped_on_disk_floor = true;
                        stop_reason = "host_disk_near_floor".to_owned();
                        let _ = supervisor.evaluate_and_issue(
                            &receipt,
                            &policy,
                            Trigger::DiskCheck,
                            disk_at,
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
        // startup entries, reconnects ended streaming entries, and issues newly ready scope
        // subscriptions even under continuous inbound traffic where `ev_rx.recv_timeout` never
        // hits `Timeout`.
        if last_timer_tick.elapsed() >= timer_every {
            last_timer_tick = Instant::now();
            let tick_at = (runtime.clock)();
            if supervisor.has_pending_cursors()
                || supervisor.has_unstarted_eligible_entry(tick_at.monotonic_ns)
                || supervisor.has_disconnected_streaming_entry()
                || supervisor.has_pending_subscription()
            {
                match supervisor.evaluate_and_issue(
                    &receipt,
                    &policy,
                    Trigger::Timer {
                        deadline_mono_ns: tick_at.monotonic_ns,
                    },
                    tick_at,
                ) {
                    Ok(Some(IssueOutcome::Issued {
                        attempt_id, intent, ..
                    })) => {
                        spawn_for_intent(
                            &plan,
                            attempt_id,
                            &intent,
                            &receipt,
                            &runtime,
                            &ev_tx,
                            &mut live_streams,
                            &mut oneshot_workers,
                        );
                    }
                    Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                    Err(SupervisorError::Tape(shut)) => {
                        stop_reason = format!("tape_shut: {shut}");
                        tape_shut_seen = true;
                        break;
                    }
                    Err(_) => {}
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
                    if let Ok(handoff_seq) = supervisor.record_handoff(
                        &receipt,
                        open_attempt_id,
                        Some(stream_id),
                        statements::HandoffResult::AcceptedByTransport {
                            sent_seq: stream_id.0,
                        },
                        at,
                    ) {
                        match supervisor.evaluate_and_issue(
                            &receipt,
                            &policy,
                            Trigger::Record(handoff_seq),
                            at,
                        ) {
                            Ok(Some(IssueOutcome::Issued {
                                attempt_id, intent, ..
                            })) => {
                                spawn_for_intent(
                                    &plan,
                                    attempt_id,
                                    &intent,
                                    &receipt,
                                    &runtime,
                                    &ev_tx,
                                    &mut live_streams,
                                    &mut oneshot_workers,
                                );
                            }
                            Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                            Err(SupervisorError::Tape(shut)) => {
                                stop_reason = format!("tape_shut: {shut}");
                                tape_shut_seen = true;
                                break;
                            }
                            Err(_) => {}
                        }
                    }
                }
                StreamEvent::ConnectFailed {
                    entry_id,
                    open_attempt_id,
                    reason,
                    at,
                } => {
                    let _ = supervisor.record_outcome(
                        &receipt,
                        open_attempt_id,
                        OutcomeKind::ConnectFailed(reason),
                        at,
                    );
                    live_streams.remove(&entry_id);
                }
                StreamEvent::SentOnStream {
                    entry_id,
                    stream_id,
                    sent_seq,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    let _ = supervisor.register_sent_evidence(sent_seq, stream_id);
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
                                let _ = supervisor.register_sent_evidence(*sent_seq, sid);
                            }
                        }
                    }
                    let _ = supervisor.record_handoff(&receipt, attempt_id, stream, result, at);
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
                        let _ = supervisor.register_received_evidence(*ack_seq, sid);
                    }
                    let _ = supervisor.record_outcome(&receipt, attempt_id, outcome, at);
                }
                StreamEvent::GraphDeltas {
                    entry_id,
                    stream_id,
                    source_seq,
                    deltas,
                    at,
                } => {
                    register_entry_stream(&mut supervisor, &entry_id, stream_id);
                    if supervisor
                        .register_received_evidence(source_seq, stream_id)
                        .is_ok()
                    {
                        if let Err(SupervisorError::Tape(shut)) = supervisor
                            .state_graph_deltas(&receipt, entry_id, source_seq, &deltas, at)
                        {
                            stop_reason = format!("tape_shut: {shut}");
                            tape_shut_seen = true;
                            break;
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
                    if supervisor
                        .register_received_evidence(source_seq, stream_id)
                        .is_ok()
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
                                    Ok(Some(IssueOutcome::Issued {
                                        attempt_id, intent, ..
                                    })) => {
                                        spawn_for_intent(
                                            &plan,
                                            attempt_id,
                                            &intent,
                                            &receipt,
                                            &runtime,
                                            &ev_tx,
                                            &mut live_streams,
                                            &mut oneshot_workers,
                                        );
                                    }
                                    Ok(Some(IssueOutcome::RefusedLocalCapability { .. }))
                                    | Ok(None) => {}
                                    Err(SupervisorError::Tape(shut)) => {
                                        stop_reason = format!("tape_shut: {shut}");
                                        tape_shut_seen = true;
                                        break;
                                    }
                                    Err(_) => {}
                                }
                            }
                            Err(SupervisorError::Tape(shut)) => {
                                stop_reason = format!("tape_shut: {shut}");
                                tape_shut_seen = true;
                                break;
                            }
                            Err(_) => {}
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
                    if let Some(mut handle) = live_streams.remove(&entry_id) {
                        if let Some(j) = handle.join.take() {
                            let _ = j.join();
                        }
                    }
                    if !has_streaming_entries
                        && live_streams.is_empty()
                        && runtime.max_duration.is_none()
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
                let tick_at = (runtime.clock)();
                if supervisor.has_pending_cursors()
                    || supervisor.has_unstarted_eligible_entry(tick_at.monotonic_ns)
                    || supervisor.has_disconnected_streaming_entry()
                    || supervisor.has_pending_subscription()
                {
                    match supervisor.evaluate_and_issue(
                        &receipt,
                        &policy,
                        Trigger::Timer {
                            deadline_mono_ns: tick_at.monotonic_ns,
                        },
                        tick_at,
                    ) {
                        Ok(Some(IssueOutcome::Issued {
                            attempt_id, intent, ..
                        })) => {
                            spawn_for_intent(
                                &plan,
                                attempt_id,
                                &intent,
                                &receipt,
                                &runtime,
                                &ev_tx,
                                &mut live_streams,
                                &mut oneshot_workers,
                            );
                        }
                        Ok(Some(IssueOutcome::RefusedLocalCapability { .. })) | Ok(None) => {}
                        Err(SupervisorError::Tape(shut)) => {
                            stop_reason = format!("tape_shut: {shut}");
                            tape_shut_seen = true;
                            break;
                        }
                        Err(_) => {}
                    }
                }
            }
            Err(RecvTimeoutError::Disconnected) => break,
        }
    }

    // Orderly stop: wake every live stream thread so each closes with `Why::Desk` and flushes
    // final `capture/passed_over`, then join all stream and one-shot worker threads before closing.
    for (_entry_id, mut handle) in live_streams {
        let _ = handle.tx.send(StreamCommand::Stop {
            attempt_id: None,
            reason: stop_reason.clone(),
        });
        let _ = handle.wake.wake();
        if let Some(j) = handle.join.take() {
            let _ = j.join();
        }
    }
    for worker in oneshot_workers {
        let _ = worker.join();
    }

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
                let _ = supervisor.register_sent_evidence(sent_seq, stream_id);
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
                            let _ = supervisor.register_sent_evidence(*sent_seq, sid);
                        }
                    }
                }
                let _ = supervisor.record_handoff(&receipt, attempt_id, stream, result, at);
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
                    let _ = supervisor.register_received_evidence(*ack_seq, sid);
                }
                let _ = supervisor.record_outcome(&receipt, attempt_id, outcome, at);
            }
            StreamEvent::GraphDeltas {
                entry_id,
                stream_id,
                source_seq,
                deltas,
                at,
            } => {
                register_entry_stream(&mut supervisor, &entry_id, stream_id);
                if supervisor
                    .register_received_evidence(source_seq, stream_id)
                    .is_ok()
                {
                    let _ =
                        supervisor.state_graph_deltas(&receipt, entry_id, source_seq, &deltas, at);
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
                if supervisor
                    .register_received_evidence(source_seq, stream_id)
                    .is_ok()
                {
                    let _ = supervisor.state_cursor(
                        &receipt,
                        entry_id,
                        source_seq,
                        Some(next_target),
                        at,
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

#[allow(clippy::too_many_arguments)]
fn spawn_for_intent(
    plan: &CapturePlan,
    attempt_id: u64,
    intent: &ActIntent,
    receipt: &Receipt,
    runtime: &RecordRuntime,
    ev_tx: &Sender<StreamEvent>,
    live_streams: &mut BTreeMap<String, LiveStreamHandle>,
    oneshot_workers: &mut Vec<JoinHandle<()>>,
) {
    match intent {
        ActIntent::OpenStream { entry_id, .. } => {
            let Some(entry) = plan.entries.iter().find(|e| &e.id == entry_id).cloned() else {
                return;
            };
            let Ok((poll, wake)) = wire::poll::WakeablePoll::new() else {
                return;
            };
            let (cmd_tx, cmd_rx) = mpsc::channel();
            let receipt_c = receipt.clone();
            let clock_c = runtime.clock.clone();
            let ev_c = ev_tx.clone();
            let projector = match (runtime.projector_factory)(&entry) {
                Ok(p) => p,
                Err(reason) => {
                    let _ = ev_tx.send(StreamEvent::Handoff {
                        entry_id: entry_id.clone(),
                        attempt_id,
                        stream: None,
                        result: statements::HandoffResult::FailedBeforeWire { reason },
                        at: (runtime.clock)(),
                    });
                    return;
                }
            };

            let join = match entry.transport {
                TransportKind::WebSocketTls => {
                    let (host_header, target_path) = split_endpoint_host_and_target(&entry);
                    let extra_headers = match sign_headers_for_entry(
                        &entry,
                        "GET",
                        &host_header,
                        &target_path,
                        (runtime.clock)().wall_ns,
                    ) {
                        Ok(h) => h,
                        Err(reason) => {
                            let _ = ev_tx.send(StreamEvent::Handoff {
                                entry_id: entry_id.clone(),
                                attempt_id,
                                stream: None,
                                result: statements::HandoffResult::FailedBeforeWire { reason },
                                at: (runtime.clock)(),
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
                        trust: runtime.trust.clone(),
                        connect_timeout: Duration::from_secs(10),
                        max_message_bytes: 16 * 1024 * 1024,
                        flush_passed_over_every: 10_000,
                    };
                    thread::Builder::new()
                        .name(format!("ws-{entry_id}"))
                        .spawn(move || {
                            run_ws_stream(cfg, receipt_c, clock_c, poll, cmd_rx, ev_c, projector);
                        })
                }
                TransportKind::TwsTcp => {
                    let cfg = TwsStreamConfig {
                        entry,
                        open_attempt_id: attempt_id,
                        version_range: "v226..228 +PACEAPI".to_owned(),
                        connect_timeout: Duration::from_secs(10),
                        max_unit_bytes: 16 * 1024 * 1024,
                    };
                    thread::Builder::new()
                        .name(format!("tws-{entry_id}"))
                        .spawn(move || {
                            run_tws_stream(cfg, receipt_c, clock_c, poll, cmd_rx, ev_c, projector);
                        })
                }
                TransportKind::Http1Tls | TransportKind::FtpPassive | TransportKind::NtpUdp => {
                    return;
                }
            };

            if let Ok(join) = join {
                live_streams.insert(
                    entry_id.clone(),
                    LiveStreamHandle {
                        tx: cmd_tx,
                        wake,
                        join: Some(join),
                    },
                );
            }
        }
        ActIntent::NtpSync { entry_id, .. } => {
            let Some(entry) = plan.entries.iter().find(|e| &e.id == entry_id).cloned() else {
                return;
            };
            let entry_id_owned = entry_id.clone();
            let receipt_c = receipt.clone();
            let clock_c = runtime.clock.clone();
            let ev_c = ev_tx.clone();
            if let Ok(worker) = thread::Builder::new()
                .name(format!("ntp-{entry_id}"))
                .spawn(move || {
                    let timeout = Duration::from_millis(entry.silence_timeout_ms);
                    let res = run_ntp_read(&entry, timeout, &receipt_c, clock_c.clone());
                    let at = clock_c();
                    match res {
                        Ok(reading) => {
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned.clone(),
                                attempt_id,
                                stream: Some(reading.stream_id),
                                result: statements::HandoffResult::AcceptedByTransport {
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
                            // Request datagram was witnessed on wire: record AcceptedByTransport
                            // so `unresolved_external_effect` stays true across live & recovery!
                            let _ = ev_c.send(StreamEvent::Handoff {
                                entry_id: entry_id_owned.clone(),
                                attempt_id,
                                stream: Some(stream_id),
                                result: statements::HandoffResult::AcceptedByTransport { sent_seq },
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
                oneshot_workers.push(worker);
            }
        }
        ActIntent::PagedRead { entry_id, .. } | ActIntent::FetchDocument { entry_id, .. } => {
            let cursor_override = match intent {
                ActIntent::PagedRead { cursor, .. } => cursor.clone(),
                ActIntent::OpenStream { .. }
                | ActIntent::Subscribe { .. }
                | ActIntent::Unsubscribe { .. }
                | ActIntent::RotateDepthSlot { .. }
                | ActIntent::FetchDocument { .. }
                | ActIntent::NtpSync { .. }
                | ActIntent::CloseStream { .. }
                | ActIntent::StopDesk { .. } => None,
            };
            let Some(entry) = plan.entries.iter().find(|e| &e.id == entry_id).cloned() else {
                return;
            };
            let entry_id_owned = entry_id.clone();
            let receipt_c = receipt.clone();
            let clock_c = runtime.clock.clone();
            let ev_c = ev_tx.clone();
            let trust_c = runtime.trust.clone();
            let mut projector = match (runtime.projector_factory)(&entry) {
                Ok(p) => p,
                Err(reason) => {
                    let _ = ev_tx.send(StreamEvent::Handoff {
                        entry_id: entry_id_owned,
                        attempt_id,
                        stream: None,
                        result: statements::HandoffResult::FailedBeforeWire { reason },
                        at: (runtime.clock)(),
                    });
                    return;
                }
            };
            let is_paged = matches!(intent, ActIntent::PagedRead { .. });

            match entry.transport {
                TransportKind::Http1Tls => {
                    let (default_host, default_target) = split_endpoint_host_and_target(&entry);
                    let (host_header, request_target) = match cursor_override {
                        Some(ref cur) => {
                            if cur.starts_with("https://") || cur.starts_with("wss://") {
                                split_url_host_and_target(cur, &entry.server_name)
                            } else {
                                (default_host, cur.clone())
                            }
                        }
                        None => (default_host, default_target),
                    };
                    let io_timeout = Duration::from_millis(entry.silence_timeout_ms);
                    // One issued act executes STRICTLY ONE HTTP GET. Any continuation cursor is
                    // reported back to the single supervisor, which checks stop & allowance state
                    // before durably issuing a separate `capture/act` for the next page.
                    if let Ok(worker) = thread::Builder::new()
                        .name(format!("http-{entry_id}-{attempt_id}"))
                        .spawn(move || {
                            let headers = match sign_headers_for_entry(
                                &entry,
                                "GET",
                                &host_header,
                                &request_target,
                                clock_c().wall_ns,
                            ) {
                                Ok(h) => h,
                                Err(reason) => {
                                    let _ = ev_c.send(StreamEvent::Handoff {
                                        entry_id: entry_id_owned,
                                        attempt_id,
                                        stream: None,
                                        result: statements::HandoffResult::FailedBeforeWire {
                                            reason,
                                        },
                                        at: clock_c(),
                                    });
                                    return;
                                }
                            };
                            let req = wire::http1::Request {
                                method: "GET".to_owned(),
                                target: request_target,
                                headers,
                                body: Vec::new(),
                            };
                            match run_http1_read(
                                &entry,
                                attempt_id,
                                &host_header,
                                &req,
                                &trust_c,
                                Duration::from_secs(10),
                                io_timeout,
                                64 * 1024 * 1024,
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
                                        let proj = projector.project_bytes(&ok.response.body);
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
                                    let at = clock_c();
                                    let _ = ev_c.send(StreamEvent::Outcome {
                                        entry_id: entry_id_owned,
                                        attempt_id,
                                        stream: None,
                                        outcome: OutcomeKind::ConnectFailed(reason),
                                        at,
                                    });
                                }
                                Err(Http1ReadErr::Indeterminate { stream_id, reason }) => {
                                    let at = clock_c();
                                    let _ = ev_c.send(StreamEvent::Handoff {
                                        entry_id: entry_id_owned,
                                        attempt_id,
                                        stream: stream_id,
                                        result: statements::HandoffResult::IndeterminateTransport {
                                            reason,
                                        },
                                        at,
                                    });
                                }
                            }
                        })
                    {
                        oneshot_workers.push(worker);
                    }
                }
                TransportKind::FtpPassive => {
                    let remote_path = ftp_remote_path(&entry);
                    let io_timeout = Duration::from_millis(entry.silence_timeout_ms);
                    if let Ok(worker) = thread::Builder::new()
                        .name(format!("ftp-{entry_id}"))
                        .spawn(move || {
                            match run_ftp_read(
                                &entry,
                                &remote_path,
                                Duration::from_secs(10),
                                io_timeout,
                                64 * 1024 * 1024,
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
                                                result:
                                                    statements::HandoffResult::AcceptedByTransport {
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
                                            // Do NOT project unverified bytes and do NOT discharge!
                                            let _ = ev_c.send(StreamEvent::Handoff {
                                                entry_id: entry_id_owned,
                                                attempt_id,
                                                stream: Some(file.data_stream_id),
                                                result:
                                                    statements::HandoffResult::IndeterminateTransport {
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
                                                result: statements::HandoffResult::Partial {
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
                                        result: statements::HandoffResult::IndeterminateTransport {
                                            reason: err.to_string(),
                                        },
                                        at: clock_c(),
                                    });
                                }
                            }
                        })
                    {
                        oneshot_workers.push(worker);
                    }
                }
                TransportKind::WebSocketTls | TransportKind::TwsTcp | TransportKind::NtpUdp => {}
            }
        }
        ActIntent::Subscribe { entry_id, .. }
        | ActIntent::Unsubscribe { entry_id, .. }
        | ActIntent::RotateDepthSlot { entry_id, .. } => {
            if let Some(handle) = live_streams.get(entry_id) {
                let _ = handle.tx.send(StreamCommand::SendAuthorized {
                    attempt_id,
                    intent: intent.clone(),
                });
                let _ = handle.wake.wake();
            } else {
                let _ = ev_tx.send(StreamEvent::Handoff {
                    entry_id: entry_id.clone(),
                    attempt_id,
                    stream: None,
                    result: statements::HandoffResult::FailedBeforeWire {
                        reason: format!("no live stream handle open for entry {entry_id:?}"),
                    },
                    at: (runtime.clock)(),
                });
            }
        }
        ActIntent::CloseStream { entry_id, reason } => {
            if let Some(handle) = live_streams.get(entry_id) {
                let _ = handle.tx.send(StreamCommand::Stop {
                    attempt_id: Some(attempt_id),
                    reason: reason.clone(),
                });
                let _ = handle.wake.wake();
            }
        }
        ActIntent::StopDesk { .. } => {}
    }
}

/// Sign orthogonal authentication headers strictly from the entry's [`AuthSpec`] and environment
/// variables inside the credential boundary. Zero secrets ever appear in plans or on tape.
pub fn sign_headers_for_entry(
    entry: &PlanEntry,
    method: &str,
    host: &str,
    path: &str,
    wall_ns: u64,
) -> Result<Vec<wire::auth::Header>, String> {
    let Some(auth) = &entry.auth else {
        return Ok(Vec::new());
    };
    match auth {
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
            let signer = wire::sign::KalshiSigner::new(key_id, &secret, &entry.id)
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
                .map_err(|err| err.to_string())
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
            let signer = wire::sign::CoinbaseCdpSigner::new(key_name, &private_key, &entry.id)
                .map_err(|err| err.to_string())?;
            let now_secs = wall_ns / 1_000_000_000;
            let header = signer
                .sign_rest_header(method, host, path, now_secs, 120)
                .map_err(|err| err.to_string())?;
            Ok(vec![header])
        }
    }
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

fn ftp_remote_path(entry: &PlanEntry) -> String {
    let stripped = match entry.endpoint.strip_prefix("ftp://") {
        Some(rest) => rest,
        None => entry.endpoint.as_str(),
    };
    match stripped.find('/') {
        Some(idx) => stripped[idx..].to_owned(),
        None => "/".to_owned(),
    }
}

fn split_endpoint_host_and_target(entry: &PlanEntry) -> (String, String) {
    split_url_host_and_target(&entry.endpoint, &entry.server_name)
}

fn split_url_host_and_target(url: &str, fallback_host: &str) -> (String, String) {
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
/// Every hash modulus lies on ONE strict divisibility chain `[1, 20, 40, 200, 2000, 10000]`, and
/// every entry's `channel` matches its exact `rust/codec` grammar identifier.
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
    CapturePlan {
        plan_version: 1,
        rows_version: "2026-12-07-canonical-v3".to_owned(),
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
            },
            PlanEntry {
                id: "kalshi_ws_ob_cohort".to_owned(),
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
                auth: kalshi_auth,
                feed: Some("communications".to_owned()),
                initial_subjects: Vec::new(),
            },
            PlanEntry {
                id: "kalshi_rest_catalog".to_owned(),
                origin: "kalshi".to_owned(),
                channel: codec::kalshi_rest_v2::GRAMMAR.to_owned(),
                form: StreamForm::PagedRead,
                transport: TransportKind::Http1Tls,
                endpoint: "https://api.elections.kalshi.com/trade-api/v2/markets?limit=1000"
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
            },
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
                max_subjects_per_connection: Some(1_000),
                auth: pmus_auth.clone(),
                feed: Some("books".to_owned()),
                initial_subjects: Vec::new(),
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
                max_subjects_per_connection: Some(1_000),
                auth: pmus_auth,
                feed: Some("books".to_owned()),
                initial_subjects: Vec::new(),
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
            },
            PlanEntry {
                id: "coinbase_rest_products".to_owned(),
                origin: "coinbase".to_owned(),
                channel: codec::coinbase_rest_v3::GRAMMAR.to_owned(),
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
            },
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
