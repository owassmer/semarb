//! In-process EXEC guard reactor (CONSTITUTION §6.3): watches compiled validity regions directly
//! on shared-memory market cells/changes and dispatches `GrantTrigger`s straight into `OrderInbox`
//! without Unix-socket IPC. Armed policies survive `decide` restarts, OOMs, and warm handoffs.
use crate::StopSignal;
use intake::hot_path::{
    market::{Bindings, Dependency, Live},
    Authorization, Region, Trigger,
};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver, Sender, TryRecvError},
        Arc, OnceLock,
    },
    thread::{self, JoinHandle},
    time::Duration,
};
use tape::{
    clock,
    shm::{cells::CellsReader, changes::ChangesReader},
    submission::PendingSubmission,
};
use view::{
    encoding::{decode_all, GrantTrigger},
    Act, Exercise, MarketRead,
};
use wire::poll::WakeHandle;

// classified(measured_machine): idle stop-check interval while no armed guard policy is active
const IDLE_POLL: Duration = Duration::from_millis(25);

type PendingReply = (String, u64, usize, Receiver<(bool, String)>);

/// Receiving half installed on `OrderInbox` in `serve_order_boundary_with_planes`.
pub struct Inbox {
    pub(super) rx: Receiver<PendingSubmission>,
    wake: Arc<OnceLock<WakeHandle>>,
}

impl Inbox {
    pub(super) fn attach_wake(&self, wake: WakeHandle) {
        let _ = self.wake.set(wake);
    }
}

/// Dispatch half shared by `orders-reactor` to push in-process `GrantTrigger`s into `OrderInbox`.
#[derive(Clone)]
struct Bus {
    tx: Sender<PendingSubmission>,
    wake: Arc<OnceLock<WakeHandle>>,
}

impl Bus {
    fn dispatch(&self, submission: PendingSubmission) -> bool {
        if self.tx.send(submission).is_err() {
            return false;
        }
        if let Some(wake) = self.wake.get() {
            let _ = wake.wake();
        }
        true
    }
}

struct ExecDispatch {
    client_order_id: String,
    slot: usize,
    read_count: usize,
    bytes: Vec<u8>,
}

/// Compiled, primed policy built during `prepare_grant` before the durable WAL switch.
pub(crate) struct PreparedPolicy {
    alternatives: Vec<u64>,
    last_expiry: u64,
    feed: ChangesReader,
    live: Live,
    dispatches: Vec<Vec<Option<ExecDispatch>>>,
    remaining: usize,
}

impl PreparedPolicy {
    /// Compile and prime a `Live` guard watcher from the verified `Exercise` templates,
    /// their authorized expiries, and the encoded `MarketRead` dependencies.
    /// Returns `Ok(None)` when the decision carries no entry orders (e.g. cancels only).
    pub(crate) fn compile(
        templates: &[Exercise],
        expires: &[u64],
        encoded_deps: &[Vec<u8>],
        cells: &mut CellsReader,
        cells_path: &Path,
        run_id: u64,
    ) -> Result<Option<Self>, String> {
        let mut entry_count = 0usize;
        for ex in templates {
            if !matches!(ex.request.act, Act::Cancel { .. }) {
                entry_count += 1;
            }
        }
        if entry_count == 0 {
            return Ok(None);
        }
        let mut deps = Vec::with_capacity(encoded_deps.len());
        for raw in encoded_deps {
            let read: MarketRead =
                decode_all(raw).map_err(|_| "malformed_trigger_dependency".to_owned())?;
            deps.push(
                Dependency::from_market_read(&read).map_err(str::to_owned)?,
            );
        }
        let mut bindings = Bindings::new(&deps).map_err(str::to_owned)?;
        let decision = templates
            .first()
            .and_then(|ex| ex.request.decision.clone())
            .ok_or_else(|| "missing_decision_reference".to_owned())?;

        let mut columns = BTreeMap::<u64, usize>::new();
        let mut alternatives = Vec::new();
        let mut regions = Vec::new();
        let mut dispatches = Vec::new();
        let mut last_expiry = 0u64;

        for (slot, (template, &expiry)) in templates.iter().zip(expires.iter()).enumerate() {
            if matches!(template.request.act, Act::Cancel { .. }) {
                continue;
            }
            let reference = template
                .request
                .decision
                .as_ref()
                .ok_or_else(|| "missing_decision_reference".to_owned())?;
            if reference.menu != decision.menu
                || reference.cut != decision.cut
                || reference.chain != decision.chain
            {
                return Err("conditional_orders_span_different_decisions".into());
            }
            let mut request = template.request.clone();
            request.deadline_monotonic_ns = expiry;
            let conditions = bindings.bind(&request).map_err(str::to_owned)?;
            let (_, reads) = bindings
                .authorization(&request.client_order_id)
                .map_err(str::to_owned)?;
            if reads.len() != template.reads.len() {
                return Err("trigger_dependency_count_mismatch".into());
            }
            let authorization = Authorization::new(&request, expiry).map_err(str::to_owned)?;
            let region_index = match columns.get(&reference.alternative) {
                Some(&idx) => idx,
                None => {
                    let idx = regions.len();
                    columns.insert(reference.alternative, idx);
                    alternatives.push(reference.alternative);
                    regions.push(Region {
                        orders: Vec::new(),
                        conditions: Vec::new(),
                        certificate: decision.menu,
                        valid_from_ns: 0,
                    });
                    dispatches.push(Vec::new());
                    idx
                }
            };
            let mut bytes = Vec::new();
            GrantTrigger::prepare(&mut bytes, slot, reads.len());
            dispatches[region_index].push(Some(ExecDispatch {
                client_order_id: request.client_order_id.clone(),
                slot,
                read_count: reads.len(),
                bytes,
            }));
            regions[region_index].conditions.extend(conditions);
            regions[region_index].orders.push((request, authorization));
            last_expiry = last_expiry.max(expiry);
        }

        let feed_path = cells_path.with_extension("changes");
        let feed = ChangesReader::open(&feed_path)
            .map_err(|err| format!("open_changes_feed: {err}"))?;
        if feed.run() != run_id || cells.run() != run_id {
            return Err("foreign_market_run".into());
        }
        let mut live = bindings
            .compile(regions)
            .map_err(str::to_owned)?
            .attach(cells, feed.position())
            .map_err(str::to_owned)?;
        live.prime(cells).map_err(str::to_owned)?;
        Ok(Some(Self {
            alternatives,
            last_expiry,
            feed,
            live,
            dispatches,
            remaining: entry_count,
        }))
    }

    /// Withdraw every region whose column had any failed order during `Rights::bind`.
    pub(crate) fn withdraw_failed(
        &mut self,
        templates: &[Exercise],
        failed: &BTreeMap<String, String>,
    ) -> Result<(), String> {
        if failed.is_empty() {
            return Ok(());
        }
        let mut failed_columns = BTreeSet::new();
        for template in templates {
            if failed.contains_key(&template.request.client_order_id) {
                if let Some(reference) = &template.request.decision {
                    failed_columns.insert(reference.alternative);
                }
            }
        }
        for (region_idx, column) in self.alternatives.iter().enumerate() {
            if failed_columns.contains(column) {
                self.live
                    .withdraw_region(region_idx)
                    .map_err(str::to_owned)?;
                for slot in &mut self.dispatches[region_idx] {
                    if slot.take().is_some() && self.remaining > 0 {
                        self.remaining -= 1;
                    }
                }
            }
        }
        Ok(())
    }
}

struct ArmedPolicy {
    seq: u64,
    boundary: u64,
    last_expiry: u64,
    feed: ChangesReader,
    live: Live,
    enabled: bool,
    dispatches: Vec<Vec<Option<ExecDispatch>>>,
    remaining: usize,
    failed: bool,
    live_flag: Arc<AtomicBool>,
}

impl ArmedPolicy {
    fn step(
        &mut self,
        bus: &Bus,
        pending_replies: &mut Vec<PendingReply>,
    ) -> Result<bool, String> {
        if !self.live_flag.load(Ordering::Acquire) {
            return Ok(false);
        }
        if clock::now().monotonic_ns >= self.last_expiry || self.remaining == 0 {
            return Ok(false);
        }
        let activate = !self.enabled && self.feed.position() >= self.boundary;
        let seq = self.seq;
        let live_flag = &self.live_flag;
        let dispatches = &mut self.dispatches;
        let remaining = &mut self.remaining;
        let failed = &mut self.failed;
        let mut emit = |trigger: Trigger<'_>, mut reads: &[MarketRead]| {
            if !live_flag.load(Ordering::Acquire) {
                return;
            }
            let group = &mut dispatches[trigger.region];
            for entry in group {
                let Some(mut dispatch) = entry.take() else {
                    *failed = true;
                    return;
                };
                if *remaining > 0 {
                    *remaining -= 1;
                }
                let (own, rest) = reads.split_at(dispatch.read_count);
                reads = rest;
                let _ = GrantTrigger::bind(
                    &mut dispatch.bytes,
                    seq,
                    trigger.deadline_monotonic_ns,
                    own,
                );
                let (rtx, rrx) = mpsc::sync_channel::<(bool, String)>(1);
                let dispatched =
                    bus.dispatch(PendingSubmission::local(dispatch.bytes, Some(rtx)));
                if !dispatched {
                    *failed = true;
                    return;
                }
                pending_replies.push((dispatch.client_order_id, seq, dispatch.slot, rrx));
            }
            debug_assert!(reads.is_empty());
        };
        if activate {
            self.live.authorize(&mut emit).map_err(str::to_owned)?;
            self.enabled = true;
        }
        self.live
            .poll(&mut self.feed, emit)
            .map_err(|err| format!("exec market feed: {err:?}"))?;
        if self.failed {
            return Err("exec reactor lost order inbox or duplicate trigger slot".into());
        }
        Ok(self.remaining > 0 && self.live_flag.load(Ordering::Acquire))
    }
}

enum ReactorMsg {
    Arm(Box<ArmedPolicy>),
    Stop,
}

/// Handle held by `orders::prepare::Context` to arm or supersede EXEC's in-process guard reactor.
/// Disjoint-origin policies stay independently armed concurrently; only superseded `seq`s are disarmed.
pub(crate) struct Handle {
    armed: std::sync::Mutex<BTreeMap<u64, Arc<AtomicBool>>>,
    tx: Sender<ReactorMsg>,
    thread: Option<JoinHandle<()>>,
}

impl Handle {
    /// Disarm specific superseded decision sequences (leaving disjoint-origin standing policies armed).
    pub(crate) fn disarm_seqs(&self, seqs: &[u64]) {
        if let Ok(mut armed) = self.armed.lock() {
            for seq in seqs {
                if let Some(flag) = armed.remove(seq) {
                    flag.store(false, Ordering::Release);
                }
            }
        }
    }

    /// Disarm every active policy (used on full desk withdrawal / Hold).
    pub(crate) fn supersede(&self, _seq: u64) {
        if let Ok(mut armed) = self.armed.lock() {
            for (_, flag) in std::mem::take(&mut *armed) {
                flag.store(false, Ordering::Release);
            }
        }
    }

    /// Atomically install a newly committed, custody-verified guard policy on EXEC while disarming
    /// only the overlapping `superseded` sequences (preserving disjoint-origin standing policies).
    pub(crate) fn activate_scoped(
        &self,
        seq: u64,
        policy: PreparedPolicy,
        superseded: &[u64],
    ) -> Result<(), String> {
        self.disarm_seqs(superseded);
        if policy.remaining == 0 {
            return Ok(());
        }
        let live_flag = Arc::new(AtomicBool::new(true));
        if let Ok(mut armed) = self.armed.lock() {
            if let Some(old) = armed.insert(seq, Arc::clone(&live_flag)) {
                old.store(false, Ordering::Release);
            }
        }
        let boundary = policy.feed.reserved();
        let armed = ArmedPolicy {
            seq,
            boundary,
            last_expiry: policy.last_expiry,
            feed: policy.feed,
            live: policy.live,
            enabled: false,
            dispatches: policy.dispatches,
            remaining: policy.remaining,
            failed: false,
            live_flag,
        };
        self.tx
            .send(ReactorMsg::Arm(Box::new(armed)))
            .map_err(|_| "exec_reactor_stopped".to_owned())
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.supersede(0);
        let _ = self.tx.send(ReactorMsg::Stop);
        if let Some(worker) = self.thread.take() {
            let _ = worker.join();
        }
    }
}

/// Create the in-process EXEC reactor handle (for `prepare::Context`) and local order inbox
/// (for `serve_order_boundary_with_planes`).
pub(crate) fn spawn(stop: StopSignal) -> Result<(Handle, Inbox), String> {
    let (order_tx, order_rx) = mpsc::channel::<PendingSubmission>();
    let wake = Arc::new(OnceLock::new());
    let bus = Bus {
        tx: order_tx,
        wake: Arc::clone(&wake),
    };
    let inbox = Inbox { rx: order_rx, wake };
    let (policy_tx, policy_rx) = mpsc::channel::<ReactorMsg>();
    let thread = thread::Builder::new()
        .name("orders-reactor".into())
        .spawn(move || run_loop(policy_rx, bus, stop))
        .map_err(|err| format!("spawn orders-reactor: {err}"))?;
    Ok((
        Handle {
            armed: std::sync::Mutex::new(BTreeMap::new()),
            tx: policy_tx,
            thread: Some(thread),
        },
        inbox,
    ))
}

fn drain_reply_logs(pending: &mut Vec<PendingReply>) {
    pending.retain(|(id, seq, slot, rx)| match rx.try_recv() {
        Ok((accepted, detail)) => {
            eprintln!(
                "{}",
                json!({
                    "exec_trigger": id,
                    "seq": seq,
                    "slot": slot,
                    "accepted": accepted,
                    "reply": detail,
                })
            );
            false
        }
        Err(TryRecvError::Empty) => true,
        Err(TryRecvError::Disconnected) => false,
    });
}

fn run_loop(
    plans: Receiver<ReactorMsg>,
    bus: Bus,
    stop: StopSignal,
) {
    let mut pending_replies: Vec<PendingReply> = Vec::new();
    let mut active: Vec<ArmedPolicy> = Vec::new();
    while !stop.is_stopped() {
        drain_reply_logs(&mut pending_replies);
        let incoming = if active.is_empty() {
            match plans.recv_timeout(IDLE_POLL) {
                Ok(msg) => Ok(msg),
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            }
        } else {
            plans.try_recv()
        };
        match incoming {
            Ok(ReactorMsg::Arm(policy)) => {
                active.retain(|p| p.seq != policy.seq && p.live_flag.load(Ordering::Acquire));
                active.push(*policy);
            }
            Ok(ReactorMsg::Stop) | Err(TryRecvError::Disconnected) => break,
            Err(TryRecvError::Empty) => {}
        }
        while let Ok(msg) = plans.try_recv() {
            match msg {
                ReactorMsg::Arm(policy) => {
                    active.retain(|p| p.seq != policy.seq && p.live_flag.load(Ordering::Acquire));
                    active.push(*policy);
                }
                ReactorMsg::Stop => {
                    drain_reply_logs(&mut pending_replies);
                    return;
                }
            }
        }
        let mut idx = 0usize;
        while idx < active.len() {
            match active[idx].step(&bus, &mut pending_replies) {
                Ok(true) => {
                    idx += 1;
                }
                Ok(false) => {
                    active.swap_remove(idx);
                }
                Err(reason) => {
                    eprintln!("capture exec reactor seq={}: {reason}", active[idx].seq);
                    active.swap_remove(idx);
                }
            }
        }
        if !active.is_empty() {
            std::hint::spin_loop();
        }
    }
    drain_reply_logs(&mut pending_replies);
}
