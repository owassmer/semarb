//! Dedicated background slow-path empirical accumulator thread (`ObservationHead`, `Fills`,
//! `Rewards`, `Markout`, and `<ring>.changes` draining).
//!
//! Strictly isolates historical market-change bursts from the hot decision loop (`ACCEPTANCE.md`
//! B3): the background worker consumes `<ring>.changes` in bounded preemptible slices while the
//! hot decision loop polls custody/catalog rings continuously, syncs live SHM `Cells` directly
//! via [`intake::markets::LiveCellsReader`], and preempts the worker at the next whole-receipt
//! boundary (`< 50 us`) only when applying a ledger step or sealing a decision snapshot.
use super::{market, prediction};
use desk::markout::latency::RoundTrips;
use desk::outcome::{
    fills::{Count as FillCount, FillEvidence, FillsSnapshot, Kind as FillKind},
    menu::PricingSnapshot,
    observation::PricingSnapshot as ObservationSnapshot,
    reward::{Count as RewardCount, Kind as RewardKind, RewardGridSnapshot, Rewards},
};
use intake::{bus::join::Follower, bus::Receipt, FoldOutcome};
use std::{
    collections::{BTreeMap, HashMap},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Condvar, Mutex, MutexGuard,
    },
    thread::{self, JoinHandle},
    time::Duration,
};
use view::{Event, Folded, Lane, Market, View};

// classified(measured_machine): bounded per-slice entry cap for background empirical draining
const EMPIRICAL_SLICE_ENTRIES: usize = 4_096;
// classified(measured_machine): bounded per-slice wall-time cap (10 ms) for background empirical draining
const EMPIRICAL_SLICE_TIME: Duration = Duration::from_millis(10);
// classified(measured_machine): idle poll cadence (2 ms) when `<ring>.changes` is caught up
const WORKER_POLL_INTERVAL: Duration = Duration::from_millis(2);

/// Immutable empirical evidence bundle sealed at a decision boundary for the pricing worker.
pub(super) struct SealedDecision {
    pub read: market::Read,
    pub obs: ObservationSnapshot,
    pub obs_digest: [u8; 32],
    pub fills: Arc<FillEvidence>,
    pub fills_digest: [u8; 32],
    pub fills_kinds: Arc<BTreeMap<FillKind, FillCount>>,
    pub rewards: Rewards,
    pub rewards_digest: [u8; 32],
    pub rewards_kinds: Arc<BTreeMap<RewardKind, RewardCount>>,
    pub routes: RoundTrips,
    pub market_cursor: Option<(u64, u64)>,
}

struct WakeState {
    paused: bool,
    stop: bool,
    has_more: bool,
}

struct Core {
    prediction: prediction::State,
    feed: market::Feed,
    lane: Lane,
    grids: Arc<RewardGridSnapshot>,
    last_fills_snapshot: Option<FillsSnapshot>,
    epoch: u64,
    cut: u64,
    fatal: Option<String>,
}

fn current_utc(view: &View) -> exact::instant::UtcInstant {
    match view.current_utc() {
        Some(now) => now,
        None => view::terms::utc_from_wall_ns(0),
    }
}

/// Incremental reward-grid invalidation accumulated across a contiguous `poll_through` batch.
#[derive(Default)]
pub(super) struct GridDirty {
    full: bool,
    listings: std::collections::BTreeSet<view::Key>,
    agreements: std::collections::BTreeSet<view::Key>,
}

impl GridDirty {
    pub(super) fn is_empty(&self) -> bool {
        !self.full && self.listings.is_empty() && self.agreements.is_empty()
    }

    pub(super) fn record_step(&mut self, step: &FoldOutcome) {
        if self.full {
            return;
        }
        for event in &step.events {
            match event {
                Event::VenueTermDeclared(_) => {
                    self.full = true;
                    self.listings.clear();
                    self.agreements.clear();
                    return;
                }
                Event::ListingDeclared { listing, .. } => {
                    self.listings.insert(view::scoped_key(listing.id()));
                }
                Event::AgreementTerms { agreement, .. } => {
                    self.agreements.insert(view::scoped_key(agreement.id()));
                }
                Event::Maintenance { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::Determination { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::OrderState { .. }
                | Event::Fill { .. }
                | Event::SourceServed { .. }
                | Event::AccountSourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::ForecastIssued { .. } => {}
            }
        }
    }
}

/// Exclusive paused view over [`Core`] while the background empirical worker is parked between
/// slices. Dropping this guard atomically unpauses and wakes the background worker.
pub(super) struct DecisionGuard<'a> {
    guard: Option<MutexGuard<'a, Core>>,
    yield_requested: &'a AtomicBool,
    wake: &'a (Mutex<WakeState>, Condvar),
}

impl Drop for DecisionGuard<'_> {
    fn drop(&mut self) {
        // Drop the `core` mutex first before acquiring `wake` so lock ordering stays acyclic.
        drop(self.guard.take());
        self.yield_requested.store(false, Ordering::Release);
        let (lock, cvar) = self.wake;
        if let Ok(mut state) = lock.lock() {
            state.paused = false;
            cvar.notify_one();
        }
    }
}

/// Immutable CoW empirical snapshot captured inside `< 5 ms` while `DecisionGuard` is held so
/// the background `empirical` worker unpauses immediately before `folding.freeze()` runs
/// (`projector_advance`), preventing `<ring>.changes` laps without deep-cloning 200k+ books or
/// weakening discontinuity soundness and replay parity.
pub(super) struct CapturedBoundary {
    epoch: u64,
    read: market::Read,
    obs: ObservationSnapshot,
    obs_digest: [u8; 32],
    fills_snapshot: FillsSnapshot,
    fills_digest: [u8; 32],
    fills_kinds: Arc<BTreeMap<FillKind, FillCount>>,
    rewards: Rewards,
    rewards_digest: [u8; 32],
    rewards_kinds: Arc<BTreeMap<RewardKind, RewardCount>>,
    routes: RoundTrips,
    market_cursor: Option<(u64, u64)>,
}

impl CapturedBoundary {
    /// Materialize owned `FillEvidence` against the frozen `PricingSnapshot` strictly from the
    /// boundary-captured CoW `FillsSnapshot` (zero lock on the unpaused `empirical` worker).
    /// Automatically resets `last_fill_evidence` whenever `reset` or `Handle::jump()` bumped
    /// `epoch`.
    pub(super) fn into_sealed(
        self,
        snapshot: &PricingSnapshot,
        reset: bool,
        last_fill_evidence: &mut (u64, Arc<FillEvidence>),
    ) -> SealedDecision {
        let empty = FillEvidence::default();
        let previous = if reset || last_fill_evidence.0 != self.epoch {
            &empty
        } else {
            &last_fill_evidence.1
        };
        let fills = Arc::new(self.fills_snapshot.into_evidence(previous, snapshot, &self.routes));
        *last_fill_evidence = (self.epoch, Arc::clone(&fills));
        SealedDecision {
            read: self.read,
            obs: self.obs,
            obs_digest: self.obs_digest,
            fills,
            fills_digest: self.fills_digest,
            fills_kinds: self.fills_kinds,
            rewards: self.rewards,
            rewards_digest: self.rewards_digest,
            rewards_kinds: self.rewards_kinds,
            routes: self.routes,
            market_cursor: self.market_cursor,
        }
    }
}

impl DecisionGuard<'_> {
    fn core(&self) -> &Core {
        self.guard.as_ref().expect("guard alive until drop")
    }

    fn core_mut(&mut self) -> &mut Core {
        self.guard.as_mut().expect("guard alive until drop")
    }

    /// Snapshot of every slot's last applied `(sequence, content_digest)` in the background
    /// empirical fold, used to compute the exact live-SHM delta ahead of `<ring>.changes`.
    pub(super) fn slot_witnesses(&self) -> HashMap<u32, (u64, [u8; 32])> {
        self.core().feed.source.slot_witnesses()
    }

    /// Copy any newer stream ticks (such as exact `NOT_INTEGER` rationals that only travel via
    /// `<ring>.changes`) from the empirical lane's market into `target` in `O(|dirty_series_ticks|)`
    /// instead of scanning all 400k+ historical venue ticks on every cut.
    pub(super) fn sync_non_integer_series(&mut self, target: &mut Market) {
        let core = self.core_mut();
        let (full, dirty) = core.feed.take_dirty_series_ticks();
        if full {
            for (key, tick) in core.lane.market.stream_ticks() {
                let needs = match target.stream_ticks().get(key) {
                    Some(existing) => tick.cut > existing.cut,
                    None => true,
                };
                if needs {
                    target.tick(key.clone(), tick.clone());
                }
            }
            return;
        }
        for key in dirty {
            let Some(tick) = core.lane.market.stream_ticks().get(&key) else {
                continue;
            };
            let needs = match target.stream_ticks().get(&key) {
                Some(existing) => tick.cut > existing.cut,
                None => true,
            };
            if needs {
                target.tick(key, tick.clone());
            }
        }
    }

    /// Apply one verified catalog/custody ledger step to `prediction` against the exact
    /// empirical lane market while the background worker stays parked across a contiguous
    /// `poll_through` batch, recording affected reward-grid keys into `dirty`.
    pub(super) fn apply_step(
        &mut self,
        prior_cut: u64,
        receipt: &Receipt,
        follower: &mut Follower,
        step: &FoldOutcome,
        dirty: &mut GridDirty,
    ) -> Result<(), String> {
        let core = self.core_mut();
        core.lane.apply_transition(&step.transition);
        core.prediction.cover(prior_cut, step.cut)?;
        std::mem::swap(follower.market_mut(), &mut core.lane.market);
        let applied = core.prediction.apply(receipt, follower.folded(), step);
        std::mem::swap(follower.market_mut(), &mut core.lane.market);
        applied?;
        core.cut = core.prediction.next();
        dirty.record_step(step);
        Ok(())
    }

    /// Incrementally refresh the resolved reward tick-grid snapshot in `O(|Δ|)` after a
    /// contiguous batch of catalog/custody steps before resuming the background empirical worker.
    pub(super) fn refresh_grids(&mut self, view: &View, dirty: &GridDirty) {
        let core = self.core_mut();
        if dirty.is_empty() && !core.prediction.rewards.has_dirty_grid_markets() {
            return;
        }
        let now = current_utc(view);
        core.prediction.rewards.refresh_grids_in_place(
            Arc::make_mut(&mut core.grids),
            view,
            &now,
            dirty.full,
            &dirty.listings,
            &dirty.agreements,
        );
    }

    /// Capture the exact decision-boundary CoW empirical snapshot and [`market::Read`] while the
    /// empirical worker is parked (`O(|dirty|)`), then consume `self` to unpause the worker
    /// immediately before `folding.freeze()` runs.
    pub(super) fn capture_boundary(
        mut self,
        cut: u64,
        wall_ns: u64,
        monotonic_ns: u64,
        live_cells: Option<market::LiveCellsRead>,
    ) -> Result<CapturedBoundary, String> {
        let profile = std::env::var_os("SEMARB_DESK_PROFILE").is_some();
        let t0 = profile.then(std::time::Instant::now);
        let core = self.core_mut();
        let routes = core.prediction.round_trips();
        let obs_digest = core.prediction.obs.digest();
        let fills_digest = core.prediction.fills.digest();
        let rewards_digest = core.prediction.rewards.digest();
        let t_digests = t0.map(|s| s.elapsed().as_secs_f64());
        let read = core
            .feed
            .seal_read(cut, &obs_digest, wall_ns, monotonic_ns, live_cells)?;
        let t_seal = t0.map(|s| s.elapsed().as_secs_f64());
        let fills_snapshot = core
            .prediction
            .fills
            .boundary_snapshot(core.last_fills_snapshot.as_ref());
        core.last_fills_snapshot = Some(fills_snapshot.clone());
        let t_fills = t0.map(|s| s.elapsed().as_secs_f64());
        let obs = core.prediction.obs.pricing_snapshot();
        let t_obs = t0.map(|s| s.elapsed().as_secs_f64());
        let rewards = core.prediction.rewards.counts();
        let t_rewards = t0.map(|s| s.elapsed().as_secs_f64());
        let fills_kinds = Arc::clone(core.prediction.fills.kinds());
        let rewards_kinds = Arc::clone(core.prediction.rewards.kinds());
        let market_cursor = core.prediction.market_cursor();
        let epoch = core.epoch;
        if profile {
            eprintln!(
                "boundary_stage {}",
                serde_json::json!({
                    "cut": cut,
                    "digests_s": t_digests,
                    "seal_s": t_seal.zip(t_digests).map(|(b, a)| b - a),
                    "fills_s": t_fills.zip(t_seal).map(|(b, a)| b - a),
                    "obs_s": t_obs.zip(t_fills).map(|(b, a)| b - a),
                    "rewards_s": t_rewards.zip(t_obs).map(|(b, a)| b - a),
                    "total_s": t_rewards,
                })
            );
        }
        Ok(CapturedBoundary {
            epoch,
            read,
            obs,
            obs_digest,
            fills_snapshot,
            fills_digest,
            fills_kinds,
            rewards,
            rewards_digest,
            rewards_kinds,
            routes,
            market_cursor,
        })
    }
}

/// Handle to the background empirical accumulator worker owned by `decide live`.
pub(super) struct Handle {
    run: u64,
    core: Arc<Mutex<Core>>,
    wake: Arc<(Mutex<WakeState>, Condvar)>,
    yield_requested: Arc<AtomicBool>,
    changed_flag: Arc<AtomicBool>,
    reread_flag: Arc<AtomicBool>,
    fatal_flag: Arc<AtomicBool>,
    worker: Option<JoinHandle<()>>,
}

impl Handle {
    pub(super) fn start(
        mut prediction: prediction::State,
        feed: market::Feed,
        emp_market: Market,
        view: &View,
        cut: u64,
    ) -> Result<Self, String> {
        let run = feed.source.run();
        let now = current_utc(view);
        let grids = Arc::new(prediction.rewards.snapshot_grids(view, &now));
        prediction.rewards.clear_grid_dirty();
        let lane = Lane::of(emp_market, view);
        let core = Arc::new(Mutex::new(Core {
            prediction,
            feed,
            lane,
            grids,
            last_fills_snapshot: None,
            epoch: 1,
            cut,
            fatal: None,
        }));
        let wake = Arc::new((
            Mutex::new(WakeState {
                paused: false,
                stop: false,
                has_more: true,
            }),
            Condvar::new(),
        ));
        let yield_requested = Arc::new(AtomicBool::new(false));
        let changed_flag = Arc::new(AtomicBool::new(false));
        let reread_flag = Arc::new(AtomicBool::new(false));
        let fatal_flag = Arc::new(AtomicBool::new(false));
        let worker = {
            let core = Arc::clone(&core);
            let wake = Arc::clone(&wake);
            let yield_requested = Arc::clone(&yield_requested);
            let changed_flag = Arc::clone(&changed_flag);
            let reread_flag = Arc::clone(&reread_flag);
            let fatal_flag = Arc::clone(&fatal_flag);
            thread::Builder::new()
                .name("empirical".into())
                .spawn(move || {
                    worker_loop(
                        core,
                        wake,
                        yield_requested,
                        changed_flag,
                        reread_flag,
                        fatal_flag,
                    );
                })
                .map_err(|e| format!("empirical thread: {e}"))?
        };
        Ok(Self {
            run,
            core,
            wake,
            yield_requested,
            changed_flag,
            reread_flag,
            fatal_flag,
            worker: Some(worker),
        })
    }

    pub(super) fn run(&self) -> u64 {
        self.run
    }

    /// Lock-free check of whether the background empirical worker advanced or reread since the
    /// last hot-loop poll (`(changed, reread)`).
    pub(super) fn take_activity(&self) -> (bool, bool) {
        (
            self.changed_flag.swap(false, Ordering::AcqRel),
            self.reread_flag.swap(false, Ordering::AcqRel),
        )
    }

    pub(super) fn pause_for_decision(&self) -> Result<DecisionGuard<'_>, String> {
        {
            let (lock, _) = &*self.wake;
            let mut state = lock.lock().map_err(|_| "empirical wake lock poisoned")?;
            state.paused = true;
        }
        self.yield_requested.store(true, Ordering::Release);
        let guard = match self.core.lock() {
            Ok(g) => g,
            Err(_) => {
                self.unpause();
                return Err("empirical core lock poisoned".into());
            }
        };
        if let Some(err) = &guard.fatal {
            let reason = err.clone();
            drop(guard);
            self.unpause();
            return Err(reason);
        }
        Ok(DecisionGuard {
            guard: Some(guard),
            yield_requested: &self.yield_requested,
            wake: &self.wake,
        })
    }

    fn unpause(&self) {
        self.yield_requested.store(false, Ordering::Release);
        let (lock, cvar) = &*self.wake;
        if let Ok(mut state) = lock.lock() {
            state.paused = false;
            cvar.notify_one();
        }
    }

    pub(super) fn check_fatal(&self) -> Result<(), String> {
        if !self.fatal_flag.load(Ordering::Acquire) {
            return Ok(());
        }
        let guard = self.pause_for_decision()?;
        drop(guard);
        Ok(())
    }

    /// Advance `prediction` and `emp_market` across a `jump::land` gap without touching live SHM.
    pub(super) fn jump(&self, to: u64, folded: &Folded) -> Result<(), String> {
        let mut paused = self.pause_for_decision()?;
        let core = paused.core_mut();
        core.prediction.jump(to, folded)?;
        core.lane = Lane::of(folded.market.clone(), &folded.view);
        core.feed.clear_dirty_series_ticks();
        let now = current_utc(&folded.view);
        core.grids = Arc::new(core.prediction.rewards.snapshot_grids(&folded.view, &now));
        core.prediction.rewards.clear_grid_dirty();
        core.last_fills_snapshot = None;
        core.epoch = core.epoch.wrapping_add(1);
        core.cut = to;
        Ok(())
    }

    /// Clear an unrecorded pending market boundary if `folding.freeze` yielded no cut.
    pub(super) fn discard_pending(&self) {
        if let Ok(mut core) = self.core.lock() {
            core.feed.discard_pending();
        }
    }

    /// Acknowledge a durable decision receipt so its pending drain prefix advances cleanly
    /// (idempotent across multiple islands sealed from the same cut).
    pub(super) fn recorded_cut(&self, ack_cut: u64) -> Result<(), String> {
        let mut paused = self.pause_for_decision()?;
        paused.core_mut().feed.recorded_cut(ack_cut)
    }

    /// Drain all currently queued `<ring>.changes` entries to idle (used on `--until` terminal
    /// shutdown so every published change before the terminal cut is folded deterministically).
    pub(super) fn drain_to_idle(&self) -> Result<bool, String> {
        let mut paused = self.pause_for_decision()?;
        let core = paused.core_mut();
        let mut any_changed = false;
        while core.feed.source.has_pending() {
            let Core {
                ref mut feed,
                ref mut lane,
                ref grids,
                ref mut prediction,
                cut,
                ..
            } = *core;
            let (changed, reread, has_more) = feed.drain_bounded(
                &mut lane.market,
                grids,
                prediction,
                cut,
                market::DrainBudget {
                    max_entries: usize::MAX,
                    max_duration: Duration::MAX,
                    yield_flag: None,
                },
            )?;
            any_changed |= changed;
            if reread {
                self.reread_flag.store(true, Ordering::Release);
            }
            if !has_more {
                break;
            }
        }
        Ok(any_changed)
    }

    /// Borrow the paired empirical state `(feed, emp_market, prediction)` briefly for attachment
    /// checkpointing while keeping the background worker cleanly parked.
    pub(super) fn with_checkpoint_state<R>(
        &self,
        f: impl FnOnce(&market::Feed, &Market, &prediction::State) -> Result<R, String>,
    ) -> Result<R, String> {
        let paused = self.pause_for_decision()?;
        let core = paused.core();
        f(&core.feed, &core.lane.market, &core.prediction)
    }

    fn shutdown(&mut self) {
        self.yield_requested.store(true, Ordering::Release);
        {
            let (lock, cvar) = &*self.wake;
            if let Ok(mut state) = lock.lock() {
                state.stop = true;
                state.paused = false;
                cvar.notify_all();
            }
        }
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn worker_loop(
    core: Arc<Mutex<Core>>,
    wake: Arc<(Mutex<WakeState>, Condvar)>,
    yield_requested: Arc<AtomicBool>,
    changed_flag: Arc<AtomicBool>,
    reread_flag: Arc<AtomicBool>,
    fatal_flag: Arc<AtomicBool>,
) {
    loop {
        {
            let (lock, cvar) = &*wake;
            let mut state = match lock.lock() {
                Ok(g) => g,
                Err(_) => return,
            };
            while !state.stop && (state.paused || !state.has_more) {
                if state.paused {
                    state = match cvar.wait(state) {
                        Ok(g) => g,
                        Err(_) => return,
                    };
                } else {
                    let (g, _) = match cvar.wait_timeout(state, WORKER_POLL_INTERVAL) {
                        Ok(res) => res,
                        Err(_) => return,
                    };
                    state = g;
                    break;
                }
            }
            if state.stop {
                return;
            }
            if state.paused {
                continue;
            }
        }
        let outcome = {
            let mut guard = match core.lock() {
                Ok(g) => g,
                Err(_) => return,
            };
            if guard.fatal.is_some() {
                return;
            }
            if !guard.feed.source.has_pending() {
                Ok(false)
            } else {
                let Core {
                    ref mut feed,
                    ref mut lane,
                    ref grids,
                    ref mut prediction,
                    cut,
                    ..
                } = *guard;
                match feed.drain_bounded(
                    &mut lane.market,
                    grids,
                    prediction,
                    cut,
                    market::DrainBudget {
                        max_entries: EMPIRICAL_SLICE_ENTRIES,
                        max_duration: EMPIRICAL_SLICE_TIME,
                        yield_flag: Some(&yield_requested),
                    },
                ) {
                    Ok((changed, reread, has_more)) => {
                        if changed {
                            changed_flag.store(true, Ordering::Release);
                        }
                        if reread {
                            reread_flag.store(true, Ordering::Release);
                        }
                        Ok(has_more)
                    }
                    Err(err) => {
                        guard.fatal = Some(err);
                        fatal_flag.store(true, Ordering::Release);
                        Err(())
                    }
                }
            }
        };
        {
            let (lock, _) = &*wake;
            if let Ok(mut state) = lock.lock() {
                match outcome {
                    Ok(has_more) => state.has_more = has_more,
                    Err(()) => return,
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::{Agreement, Scoped};
    use intake::markets::LiveCellsReader;
    use tape::shm::{
        cells::{CellBook, Cells},
        changes::{Change, Images, Level, Made, Top},
    };

    #[test]
    fn background_empirical_worker_drains_preempts_and_seals_live_delta_cleanly() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-empirical-worker-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let ring = dir.join("pub.ring");
        let cells = Cells::with_change_capacity(&ring.with_extension("cells"), 11, 256).unwrap();
        let changes = cells.changes();
        let a = Agreement::of(Scoped::of(b"kalshi/market", b"EMP-A"));
        let b = Agreement::of(Scoped::of(b"kalshi/market", b"EMP-B"));
        let slot_a = cells.slot("kalshi", a.id().registry(), a.id().code()).unwrap();
        let slot_b = cells.slot("kalshi", b.id().registry(), b.id().code()).unwrap();

        let publish = |slot: u32, r: u64, bid: i64, ask: i64| {
            let bids = [(bid, 5)];
            let asks = [(ask, 5)];
            let cb = CellBook {
                book_sequence: r,
                receipt: r,
                epoch: 0,
                wall_ns: r * 1_000_000,
                monotonic_ns: r * 1_000_000,
                stream_id: 1,
                bid_scales: (2, 0),
                ask_scales: (2, 0),
                flags: 0,
                bids: &bids,
                asks: &asks,
            };
            let seq = cells.write(slot, &cb).unwrap();
            let made = Made {
                receipt: r,
                stream_id: 1,
                wall_ns: r * 1_000_000,
                monotonic_ns: r * 1_000_000,
            };
            let top = Top {
                epoch: 0,
                held: true,
                bid: Some(Level { price: bid, quantity: 5, price_scale: 2, quantity_scale: 0 }),
                ask: Some(Level { price: ask, quantity: 5, price_scale: 2, quantity_scale: 0 }),
            };
            let mut images = Images::default();
            images.push(0, slot, seq, &cb);
            changes
                .publish_images(made, &[Change::Book { slot, cell_seq: seq, top }], &mut images)
                .unwrap();
        };

        publish(slot_a, 1, 45, 55);
        publish(slot_b, 2, 46, 56);

        let pred = prediction::State::new().unwrap();
        let feed = market::Feed::open(&ring).unwrap();
        let view = View::default();
        let handle = Handle::start(pred, feed, Market::default(), &view, 0).unwrap();

        // Background worker drains the initial burst asynchronously without hot-loop blocking.
        handle.drain_to_idle().unwrap();
        handle.check_fatal().unwrap();

        let mut live_reader = LiveCellsReader::open(&ring).unwrap();
        let mut live_market = Market::default();
        let synced = live_reader.sync(&mut live_market).unwrap();
        assert_eq!(synced.books_applied, 2);

        // Park worker, verify zero live_cells delta when caught up, then publish a newer live book
        // directly into SHM Cells while worker is parked and verify exact delta sealing.
        let guard = handle.pause_for_decision().unwrap();
        assert!(
            live_reader.witnesses_ahead_of(&guard.slot_witnesses()).is_empty(),
            "caught-up empirical worker must have zero live_cells delta"
        );
        publish(slot_a, 3, 47, 57);
        let synced2 = live_reader.sync(&mut live_market).unwrap();
        assert_eq!(synced2.books_applied, 1);
        let ahead = live_reader.witnesses_ahead_of(&guard.slot_witnesses());
        assert_eq!(ahead.len(), 1);
        let live_read = market::commit_live_cells(&ahead);
        assert!(live_read.is_some());

        let stamp = view::Stamp { wall_ns: 10_000_000, monotonic_ns: 10_000_000 };
        // Capture the atomic CoW empirical boundary + live_cells delta inside the short guard and
        // immediately drop `guard` BEFORE `projector.advance` runs!
        let boundary = guard
            .capture_boundary(0, stamp.wall_ns, stamp.monotonic_ns, live_read)
            .unwrap();

        // While the slow freeze runs, publish receipt 4 to `<ring>.changes`: the unpaused
        // background empirical worker must drain it continuously instead of stalling & lapping!
        publish(slot_b, 4, 48, 58);
        handle.drain_to_idle().unwrap();

        let mut folded = Folded { view: View::default(), market: live_market.clone() };
        folded.apply(
            0,
            stamp,
            &Event::Maintenance {
                origin: "kalshi".into(),
                active: false,
            },
        );
        let utc = view::terms::utc_from_wall_ns(stamp.wall_ns);
        let bankroll = Arc::new(
            crate::BankrollState::from_view(
                &folded,
                &mut crate::Compiler::default(),
                crate::numeraire(),
                &utc,
            )
            .unwrap(),
        );
        let clocks = Arc::new(view::market::MarketClocks::at(&folded.market, 0));
        let mut projector = desk::outcome::menu::Projector::default();
        let slots = (0..folded.market.cells().len()).collect();
        projector.observe(&slots, &clocks);
        let snap = projector.advance(&folded, bankroll, clocks, stamp).unwrap();
        let mut last_fill_evidence = (0u64, Arc::new(FillEvidence::default()));
        let sealed = boundary.into_sealed(&snap, true, &mut last_fill_evidence);
        assert!(sealed.read.live_cells.is_some());
        assert_eq!(last_fill_evidence.0, 1);
        handle.recorded_cut(snap.cut).unwrap();
        // Sibling island acking the exact same sealed cut must also succeed cleanly.
        handle.recorded_cut(snap.cut).unwrap();

        // Background worker already drained receipt 4 while `projector.advance` ran; sync live
        // reader to receipt 4 and confirm delta is empty.
        let _ = live_reader.sync(&mut live_market).unwrap();
        let guard2 = handle.pause_for_decision().unwrap();
        assert!(
            live_reader.witnesses_ahead_of(&guard2.slot_witnesses()).is_empty(),
            "empirical worker must have drained receipt 4 continuously during freeze"
        );
        drop(guard2);
        // Adversarial control: discarding an unused pending boundary leaves handle clean.
        let guard3 = handle.pause_for_decision().unwrap();
        let _unused = guard3
            .capture_boundary(0, stamp.wall_ns + 1, stamp.monotonic_ns + 1, None)
            .unwrap();
        handle.discard_pending();
        // Adversarial control: jump() bumps epoch so `into_sealed` automatically discards stale
        // `last_fill_evidence` without the caller tracking jump resets manually.
        handle.jump(0, &folded).unwrap();
        let guard4 = handle.pause_for_decision().unwrap();
        let b4 = guard4
            .capture_boundary(0, stamp.wall_ns + 2, stamp.monotonic_ns + 2, None)
            .unwrap();
        let _ = b4.into_sealed(&snap, false, &mut last_fill_evidence);
        assert_eq!(last_fill_evidence.0, 2, "jump must advance epoch and reset fill evidence carry");
        handle.discard_pending();
        drop(handle);
        drop(cells);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
