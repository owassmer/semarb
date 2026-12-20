//! The first selected publication opens coverage. Each later receipt that
//! changes this book counts once, even if the final touch is unchanged.
//!
//! Coverage is only what was observed. Where the change feed skipped
//! changes, no window spans the skipped interval: changes missed there would
//! understate the depletion rate. Each window's exposure before it is banked
//! for its book, and its coverage restarts at its socket's first publication
//! after it. The rate bound pools the banked and the current exposure.
use super::{BookIndex, Event, Fills, Folded, Key, depth};
use crate::outcome::{
    observation::{checkpoint::record, q_f64},
    sleeve::u64_to_f64,
};
use exact::{name::Agreement, num::Q};
use intake::markets::Observed;
use sha2_checkpoint::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use tape::shm::changes::Made;
use view::{Op, Transition};

/// Changes counted and nanoseconds covered.
type Exposure = (u64, u64);
/// One factored pre-gap continuous observation span: `(gap_epoch, start_ns, end_ns)`.
pub(super) type BankedWindow = (u64, u64, u64);

/// Connection-level coverage state for one `(origin, stream, epoch)` shared across all books on
/// that socket inside [`super::evidence::FillEvidence`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct SocketWindow {
    pub(super) resumed: Option<u64>,
    pub(super) through: u64,
}

pub(super) type SocketWindows =
    std::collections::HashMap<String, std::collections::HashMap<(u64, u64), SocketWindow>>;

/// Per-book activity state retained inside [`super::evidence::FillEvidence`]. Independent of
/// socket ticks and trigger intervals so unchanged books keep their entry across cuts.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct BookWindow {
    pub(super) stream: u64,
    pub(super) epoch: u64,
    start: u64,
    last: u64,
    events: u64,
    reread: bool,
    banked: Option<Exposure>,
    pub(super) banked_windows: Box<[BankedWindow]>,
    /// Merged current + banked conditional depletion event counts keyed by raw interned series id.
    pub(super) cond_events: Box<[(u32, u64)]>,
}

impl BookWindow {
    /// Resolve `(unconditional_span, active_bounds)` at the cut's shared socket table and observed
    /// timestamp, matching [`Activity::book_cond_evidence`] and [`Activity::span_and_triggered`].
    pub(super) fn resolve(
        &self,
        origin: &str,
        continuity: Option<(u64, u64)>,
        sockets: &SocketWindows,
    ) -> Option<(Option<Exposure>, (u64, u64))> {
        let (socket, through) = match continuity {
            None if self.stream == 0 => (None, self.last),
            Some((stream, epoch)) if (stream, epoch) == (self.stream, self.epoch) => {
                let sock = sockets.get(origin)?.get(&(stream, epoch))?;
                // An unbroken TCP/TLS stream `(stream, epoch)` proves zero changes arrived on this
                // book through `sock.through`, even for venues that omit per-book sequence numbers.
                (Some(sock), sock.through)
            }
            Some(_) | None => return None,
        };
        let start = if self.reread {
            socket?.resumed?
        } else {
            if through < self.last {
                return None;
            }
            self.start
        };
        if through <= start {
            return None;
        }
        let current = (self.events, through - start);
        let uncond = match self.banked {
            Some((be, bd)) => current
                .0
                .checked_add(be)
                .and_then(|e| current.1.checked_add(bd).map(|d| (e, d))),
            None => Some(current),
        };
        Some((uncond, (start, through)))
    }
}

/// Resolve continuous zero-change observation for a live book that holds no post-attach `Window`
/// (`window == None`), strictly from its own unbroken live WS socket `(stream, epoch)`:
/// - requires a live WS stream (`stream != 0`),
/// - requires an unbroken observed socket interval `resumed = Some(r)` with `through > r`,
/// - requires `book_own_observed <= r` so a newly listed book or direct SHM cell ahead of
///   `.changes` can never manufacture quiet seconds before its publication enters `.changes`.
///
/// Any `Activity::gap()` clears `resumed` to `None`, failing closed immediately.
pub(super) fn resolve_quiet_unbroken_socket(
    continuity: Option<(u64, u64)>,
    book_own_observed: Option<u64>,
    socket: Option<SocketWindow>,
) -> Option<(Exposure, (u64, u64))> {
    let (stream, _) = continuity?;
    if stream == 0 {
        return None;
    }
    let sock = socket?;
    let resumed = sock.resumed?;
    let own = book_own_observed?;
    if own > resumed || sock.through <= resumed {
        return None;
    }
    Some(((0, sock.through - resumed), (resumed, sock.through)))
}

/// Canonical publisher series coordinate `(party, quantity)` matching
/// `Observed::Series`, `Event::StreamTick`, and `GuardSource::Stream`.
pub(super) type SeriesKey = (Key, Key);

// classified(wire_fact): SI nanoseconds in one second
const NS_PER_SEC: f64 = 1_000_000_000.0;
// classified(estimated_band): minimum consecutive returns before volatility-normalized triggering
const MIN_VAR_RETURNS: u64 = 15;
// classified(estimated_band): maximum inter-tick gap (60 s) treated as one continuous return
const MAX_STEP_NS: u64 = 60_000_000_000;
// classified(estimated_band): 5-minute EWMA time constant for causal series return variance
const EWMA_TAU_S: f64 = 300.0;
// classified(estimated_band): 3-sigma volatility-normalized jump threshold
const TRIGGER_Z: f64 = 3.0;
// classified(estimated_band): 5-second post-jump race window for conditional depletion exposure
const TRIGGER_WINDOW_NS: u64 = 5_000_000_000;
// classified(measured_machine): hard cap on retained trigger intervals per series within one epoch
const HARD_MAX_TRIGGER_INTERVALS: usize = 4096;
// classified(measured_machine): bound retained archived trigger epochs per series across gaps
const MAX_ARCHIVED_EPOCHS: usize = 64;
// classified(measured_machine): bound retained pre-gap observation windows per book
const MAX_BANKED_WINDOWS: usize = 64;
// classified(measured_machine): cap per-book dirty tracking ring before triggering one bulk evidence sync
const MAX_DIRTY_BOOKS: usize = 32_768;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct TriggerInterval {
    start_ns: u64,
    end_ns: u64,
    cum_before_ns: u64,
}

record!(TriggerInterval {
    start_ns,
    end_ns,
    cum_before_ns
});

fn cum_triggered_in(intervals: &[TriggerInterval], t: u64) -> u64 {
    let idx = intervals.partition_point(|iv| iv.start_ns <= t);
    let Some(prev) = idx.checked_sub(1) else {
        return 0;
    };
    let iv = &intervals[prev];
    let clamped = if t < iv.end_ns { t } else { iv.end_ns };
    iv.cum_before_ns + (clamped - iv.start_ns)
}

fn overlap_intervals(intervals: &[TriggerInterval], start_ns: u64, through_ns: u64) -> u64 {
    if through_ns <= start_ns || intervals.is_empty() {
        return 0;
    }
    cum_triggered_in(intervals, through_ns) - cum_triggered_in(intervals, start_ns)
}

fn active_in_intervals(intervals: &[TriggerInterval], t: u64) -> bool {
    let Some(last) = intervals.last() else {
        return false;
    };
    if t > last.end_ns {
        return false;
    }
    let idx = intervals.partition_point(|iv| iv.start_ns <= t);
    let Some(prev) = idx.checked_sub(1) else {
        return false;
    };
    t <= intervals[prev].end_ns
}

#[derive(Clone, Default)]
struct SeriesTracker {
    /// Last continuously observed `(monotonic_ns, positive_value)`. Cleared on every gap so no
    /// return spans unobserved time.
    last: Option<(u64, f64)>,
    returns: u64,
    variance_per_s: f64,
    /// Disjoint, sorted, merged post-jump intervals `[start_ns, end_ns]` in the current gap epoch.
    intervals: Vec<TriggerInterval>,
    /// Pre-gap trigger intervals archived by `gap_epoch`, avoiding any `books × series` Cartesian
    /// banking explosion on gaps.
    archived: Vec<(u64, Vec<TriggerInterval>)>,
}

record!(SeriesTracker {
    last,
    returns,
    variance_per_s,
    intervals,
    archived
});

impl SeriesTracker {
    /// Exact triggered nanoseconds overlapping continuously observed `[start_ns, through_ns]` in
    /// the current gap epoch.
    fn overlap_ns(&self, start_ns: u64, through_ns: u64) -> u64 {
        overlap_intervals(&self.intervals, start_ns, through_ns)
    }

    /// Exact triggered nanoseconds overlapping continuously observed `[start_ns, through_ns]` in
    /// `epoch` (`current_epoch` or an archived pre-gap epoch).
    fn overlap_in_epoch(&self, current_epoch: u64, epoch: u64, start_ns: u64, through_ns: u64) -> u64 {
        if epoch == current_epoch {
            return self.overlap_ns(start_ns, through_ns);
        }
        match self.archived.binary_search_by_key(&epoch, |(ep, _)| *ep) {
            Ok(idx) => overlap_intervals(&self.archived[idx].1, start_ns, through_ns),
            Err(_) => 0,
        }
    }

    /// Archive the current epoch's trigger intervals on a gap/close and clear live intervals so
    /// pre-gap jumps never bleed into post-gap observation spans.
    fn archive_epoch(&mut self, epoch: u64) {
        self.last = None;
        let current = std::mem::take(&mut self.intervals);
        if !current.is_empty() {
            self.archived.push((epoch, current));
            if self.archived.len() > MAX_ARCHIVED_EPOCHS {
                let drop_count = self.archived.len() - MAX_ARCHIVED_EPOCHS;
                self.archived.drain(..drop_count);
            }
        }
    }

    /// Whether `t` lies inside any active post-jump trigger interval in the current epoch.
    fn is_active_at(&self, t: u64) -> bool {
        active_in_intervals(&self.intervals, t)
    }

    fn open_trigger(&mut self, start_ns: u64) {
        let end_ns = start_ns + TRIGGER_WINDOW_NS;
        if let Some(last) = self.intervals.last_mut() {
            if start_ns <= last.end_ns {
                if end_ns > last.end_ns {
                    last.end_ns = end_ns;
                }
                return;
            }
            let cum_before_ns = last.cum_before_ns + (last.end_ns - last.start_ns);
            self.intervals.push(TriggerInterval {
                start_ns,
                end_ns,
                cum_before_ns,
            });
        } else {
            self.intervals.push(TriggerInterval {
                start_ns,
                end_ns,
                cum_before_ns: 0,
            });
        }
    }

    fn observe(&mut self, monotonic_ns: u64, value: f64) -> bool {
        let mut triggered = false;
        if let Some((prev_ns, prev_val)) = self.last {
            if monotonic_ns <= prev_ns {
                return false;
            }
            let dt_ns = monotonic_ns - prev_ns;
            if dt_ns <= MAX_STEP_NS {
                let dt_s = u64_to_f64(dt_ns) / NS_PER_SEC;
                let ret = (value / prev_val).ln();
                if ret.is_finite() && dt_s > 0.0 {
                    // Test jump strictly against causal prior variance before updating.
                    if self.returns >= MIN_VAR_RETURNS && self.variance_per_s > 0.0 {
                        let sigma_step = (self.variance_per_s * dt_s).sqrt();
                        if sigma_step.is_finite() && ret.abs() >= TRIGGER_Z * sigma_step {
                            self.open_trigger(monotonic_ns);
                            triggered = true;
                        }
                    }
                    let inst_var = (ret * ret) / dt_s;
                    if inst_var.is_finite() {
                        if self.returns < MIN_VAR_RETURNS {
                            let n = self.returns + 1;
                            self.variance_per_s +=
                                (inst_var - self.variance_per_s) / u64_to_f64(n);
                        } else {
                            let w = 1.0 - (-dt_s / EWMA_TAU_S).exp();
                            self.variance_per_s =
                                ((1.0 - w) * self.variance_per_s + w * inst_var).max(0.0);
                        }
                        self.returns += 1;
                    }
                }
            }
        }
        self.last = Some((monotonic_ns, value));
        triggered
    }

    fn cap_intervals(&mut self) {
        if self.intervals.len() <= HARD_MAX_TRIGGER_INTERVALS {
            return;
        }
        let drop_count = self.intervals.len() - (HARD_MAX_TRIGGER_INTERVALS / 2);
        self.intervals.drain(..drop_count);
        let mut cum = 0u64;
        for iv in &mut self.intervals {
            iv.cum_before_ns = cum;
            cum += iv.end_ns - iv.start_ns;
        }
    }
}

/// Shared, factored snapshot of triggered series intervals for [`super::evidence::FillEvidence`].
/// Stored once per decision (~136 series) instead of expanding `books × series` (~24M tuples).
#[derive(Clone, Default)]
pub(super) struct TriggerSnapshot {
    current_epoch: u64,
    index: BTreeMap<SeriesKey, u32>,
    sid_of_snap: Vec<u32>,
    series: Vec<SeriesIntervals>,
}

#[derive(Clone)]
struct SeriesIntervals {
    current: Vec<TriggerInterval>,
    archived: Vec<(u64, Vec<TriggerInterval>)>,
}

impl TriggerSnapshot {
    pub(super) fn worst_triggered_raw(
        &self,
        active_bounds: Option<(u64, u64)>,
        banked_windows: &[(u64, u64, u64)],
        raw_cond_events: &[(u32, u64)],
        streams: &[SeriesKey],
        now_ns: u64,
    ) -> Option<Exposure> {
        if streams.is_empty() || self.series.is_empty() {
            return None;
        }
        depth::worst_triggered(streams.iter().filter_map(|series_key| {
            let &idx = self.index.get(series_key)?;
            let pos = match usize::try_from(idx) {
                Ok(i) => i,
                Err(_) => return None,
            };
            let entry = self.series.get(pos)?;
            let raw_sid = *self.sid_of_snap.get(pos)?;
            if !active_in_intervals(&entry.current, now_ns) {
                return None;
            }
            let mut duration = match active_bounds {
                Some((start, end)) => overlap_intervals(&entry.current, start, end),
                None => 0,
            };
            for &(ep, s, e) in banked_windows {
                let d = if ep == self.current_epoch {
                    overlap_intervals(&entry.current, s, e)
                } else {
                    match entry.archived.binary_search_by_key(&ep, |(a, _)| *a) {
                        Ok(pos) => overlap_intervals(&entry.archived[pos].1, s, e),
                        Err(_) => 0,
                    }
                };
                duration = duration.checked_add(d)?;
            }
            if duration == 0 {
                return None;
            }
            let events = match raw_cond_events.binary_search_by_key(&raw_sid, |(k, _)| *k) {
                Ok(pos) => raw_cond_events[pos].1,
                Err(_) => 0,
            };
            Some((events, duration))
        }))
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Window {
    stream: u64,
    epoch: u64,
    start: u64,
    last: u64,
    receipt: u64,
    events: u64,
    /// Read again after skipped changes: covered from its socket's first
    /// publication after them, with no change counted before it.
    reread: bool,
    /// Sparse changes on this book observed while a series' post-jump trigger window was active,
    /// keyed by dense interned series id (`Activity::series_keys`) for zero-allocation hot updates.
    cond_events: Vec<(u32, u64)>,
    /// Derived 1-based slot in `Activity::dirty_log` when `dirty_bulk == bulk_gen + 1`.
    dirty_slot: u32,
    dirty_bulk: u32,
}

impl Window {
    fn observed_bounds(&self, socket: Option<&Socket>, through: u64) -> Option<(u64, u64)> {
        let start = if self.reread {
            socket.filter(|s| s.epoch == self.epoch)?.resumed?
        } else {
            if through < self.last {
                return None;
            }
            self.start
        };
        (through > start).then_some((start, through))
    }
}

#[derive(Clone, Default)]
struct Socket {
    epoch: u64,
    through: u64,
    /// The socket's first publication since it opened, changed epoch or
    /// resumed after skipped changes.
    resumed: Option<u64>,
    /// Selected books only. A socket closing invalidates exactly these windows.
    members: BTreeSet<Key>,
}

record!(Socket {
    epoch,
    through,
    resumed,
    members
});

#[derive(Clone, Default)]
struct Origin {
    registries: BTreeMap<Vec<u8>, BTreeMap<Vec<u8>, Window>>,
    sockets: BTreeMap<u64, Socket>,
}

record!(Origin {
    registries,
    sockets
});

type OriginExposures = (
    Vec<((String, Key), Exposure)>,
    Vec<((String, Key), (u64, u64, u64))>,
    Vec<(((String, Key), u32), u64)>,
);

impl Origin {
    fn detach(&mut self, stream: u64, key: &Key) {
        let socket = self.sockets.get_mut(&stream).expect("book has a socket");
        assert!(socket.members.remove(key));
        if socket.members.is_empty() {
            self.sockets.remove(&stream);
        }
    }

    fn remove(&mut self, registry: &[u8], code: &[u8]) -> Option<Window> {
        let entries = self.registries.get_mut(registry)?;
        let window = entries.remove(code)?;
        if entries.is_empty() {
            self.registries.remove(registry);
        }
        Some(window)
    }

    /// Every window's unconditional exposure, its factored `(gap_epoch, start, end)` span (only
    /// when any series triggered in this epoch), and its sparse non-zero post-jump event counts.
    /// Runs in O(|books| + |sparse triggered book events|) with zero `books × series` Cartesian blowup.
    fn exposures(
        &self,
        origin: &str,
        gap_epoch: u64,
        any_triggered: bool,
    ) -> OriginExposures {
        let mut uncond = Vec::new();
        let mut windows = Vec::new();
        let mut cond_events = Vec::new();
        for (registry, entries) in &self.registries {
            for (code, window) in entries {
                let socket = self.sockets.get(&window.stream);
                // A streamless book stands on its own receipts. A socket's
                // later publication extends the coverage of every member.
                let through = socket
                    .filter(|s| window.stream != 0 && s.epoch == window.epoch)
                    .map(|s| s.through)
                    .into_iter()
                    .fold(window.last, u64::max);
                let Some((start, end)) = window.observed_bounds(socket, through) else {
                    continue;
                };
                let name = (origin.to_owned(), (registry.clone(), code.clone()));
                uncond.push((name.clone(), (window.events, end - start)));
                if any_triggered {
                    windows.push((name.clone(), (gap_epoch, start, end)));
                }
                for &(series_id, count) in &window.cond_events {
                    if count > 0 {
                        cond_events.push(((name.clone(), series_id), count));
                    }
                }
            }
        }
        (uncond, windows, cond_events)
    }
}

#[derive(Clone, Default)]
pub(super) struct Activity {
    books: BTreeMap<String, Origin>,
    /// Exposure each book showed before skipped changes or a closed socket.
    banked: BTreeMap<(String, Key), Exposure>,
    /// Factored pre-gap `(gap_epoch, start, end)` spans per book (O(|books|), zero `books × series` blowup).
    banked_windows: BTreeMap<(String, Key), Vec<BankedWindow>>,
    /// Sparse non-zero post-jump event counts banked per book and interned series id before
    /// skipped changes or close.
    cond_banked_events: BTreeMap<(String, Key), Vec<(u32, u64)>>,
    /// Monotonic gap epoch separating pre-gap and post-gap trigger intervals exactly.
    gap_epoch: u64,
    /// Dense interned table of publisher truth series keys (index == `u32` series id).
    series_keys: Vec<SeriesKey>,
    /// Online causal volatility-normalized jump trackers indexed by `u32` series id.
    series_trackers: Vec<SeriesTracker>,
    /// The capture run whose stream identifiers the windows name.
    run: Option<u64>,
    /// True iff this capture run had a skipped prefix (`from < to`, e.g. mid-run attach or ring
    /// lap), meaning pre-attach books on unbroken live WS sockets may legitimately hold no local
    /// `Window` yet. Strictly `false` when a new run started from `0` with nothing skipped.
    run_has_skipped: bool,
    /// The lifecycle each listing last stated in tape order, as encoded kind
    /// and detail. A venue restates an unchanged lifecycle with its books; as
    /// in the market cells, only a different statement is a change. Never
    /// persisted: the cells path does not hold it, and after a restore the
    /// first statement retires the window, as a fresh socket's does.
    pub(super) stated: BTreeMap<(String, Key), (Vec<u8>, String)>,
    /// Derived reverse lookup `SeriesKey -> u32` series id (synced lazily after restore).
    series_id_of: BTreeMap<SeriesKey, u32>,
    /// Derived active trigger list `(series_id, last_start_ns, last_end_ns)` for series holding
    /// non-empty current-epoch intervals, enabling zero-allocation L1 scans in `publish`.
    active_triggers: Vec<(u32, u64, u64)>,
    /// Derived ceiling over active trigger `end_ns` across `series_trackers` (`None` until synced).
    max_trigger_end_ns: Option<u64>,
    /// Derived incremental dirty tracking for O(|changed|) `FillEvidence` sealing.
    change_seq: u64,
    bulk_gen: u32,
    dirty_log: Vec<(u64, (String, Key))>,
    evidence: Sha256,
}

record!(Window {
    stream,
    epoch,
    start,
    last,
    receipt,
    events,
    reread,
    cond_events;
    derive dirty_slot, dirty_bulk
});
record!(Activity {
    books,
    banked,
    banked_windows,
    cond_banked_events,
    gap_epoch,
    series_keys,
    series_trackers,
    run,
    run_has_skipped,
    evidence;
    derive stated, series_id_of, active_triggers, max_trigger_end_ns, change_seq, bulk_gen, dirty_log
});

impl Activity {
    pub(super) fn digest(&self) -> [u8; 32] {
        self.evidence.clone().finalize().into()
    }

    fn identify(&mut self, tag: u8, origin: &str, listing: Option<&Agreement>) {
        self.evidence.update([tag]);
        let mut field = |bytes: &[u8]| {
            self.evidence.update(
                u64::try_from(bytes.len())
                    .expect("field length")
                    .to_le_bytes(),
            );
            self.evidence.update(bytes);
        };
        field(origin.as_bytes());
        if let Some(listing) = listing {
            field(listing.id().registry());
            field(listing.id().code());
        }
    }

    fn bank(&mut self, name: (String, Key), (events, duration): Exposure) {
        let held = self.banked.entry(name.clone()).or_default();
        if let (Some(e), Some(d)) = (held.0.checked_add(events), held.1.checked_add(duration)) {
            *held = (e, d);
        } else {
            // No sum is stated past 2^64: the book's history is withdrawn.
            self.banked.remove(&name);
        }
    }

    fn bank_window(&mut self, name: (String, Key), span: (u64, u64, u64)) {
        let list = self.banked_windows.entry(name).or_default();
        list.push(span);
        if list.len() > MAX_BANKED_WINDOWS {
            let drop_count = list.len() - MAX_BANKED_WINDOWS;
            list.drain(..drop_count);
        }
    }

    fn sync_derived(&mut self) {
        if self.series_id_of.len() != self.series_keys.len() {
            self.series_id_of.clear();
            for (idx, key) in self.series_keys.iter().enumerate() {
                let sid = u32::try_from(idx).expect("series id fits u32");
                self.series_id_of.insert(key.clone(), sid);
            }
        }
        self.active_triggers.clear();
        let mut ceiling = 0u64;
        for (idx, tracker) in self.series_trackers.iter().enumerate() {
            if let Some(last) = tracker.intervals.last() {
                let sid = u32::try_from(idx).expect("series id fits u32");
                self.active_triggers.push((sid, last.start_ns, last.end_ns));
                if last.end_ns > ceiling {
                    ceiling = last.end_ns;
                }
            }
        }
        self.max_trigger_end_ns = Some(ceiling);
    }

    fn lookup_series_id(&self, series_key: &SeriesKey) -> Option<u32> {
        if let Some(&sid) = self.series_id_of.get(series_key) {
            return Some(sid);
        }
        let pos = self.series_keys.iter().position(|k| k == series_key)?;
        Some(u32::try_from(pos).expect("series id fits u32"))
    }

    fn intern_series(&mut self, series_key: &SeriesKey) -> u32 {
        if self.series_id_of.len() != self.series_keys.len() {
            self.sync_derived();
        }
        if let Some(&sid) = self.series_id_of.get(series_key) {
            return sid;
        }
        let sid = u32::try_from(self.series_keys.len()).expect("series id fits u32");
        self.series_keys.push(series_key.clone());
        self.series_trackers.push(SeriesTracker::default());
        self.series_id_of.insert(series_key.clone(), sid);
        sid
    }

    fn bank_cond_events(&mut self, (name, series_id): ((String, Key), u32), events: u64) {
        if events == 0 {
            return;
        }
        let per_book = self.cond_banked_events.entry(name.clone()).or_default();
        if let Some(pos) = per_book.iter().position(|(id, _)| *id == series_id) {
            if let Some(sum) = per_book[pos].1.checked_add(events) {
                per_book[pos].1 = sum;
            } else {
                per_book.swap_remove(pos);
                if per_book.is_empty() {
                    self.cond_banked_events.remove(&name);
                }
            }
        } else {
            per_book.push((series_id, events));
        }
    }

    /// Observe one publisher series tick, detecting volatility-normalized jumps strictly from
    /// prior causal variance and bounding retained trigger intervals without scanning books.
    pub(super) fn series_tick(
        &mut self,
        party: &Key,
        quantity: &Key,
        monotonic_ns: u64,
        value: &Q,
    ) {
        if party.0 != b"publisher" || party.1 != quantity.0 {
            return;
        }
        let x = q_f64(value);
        if !x.is_finite() || x <= 0.0 {
            return;
        }
        if self.max_trigger_end_ns.is_none() {
            self.sync_derived();
        }
        let series_key = (party.clone(), quantity.clone());
        let sid = self.intern_series(&series_key);
        let pos = usize::try_from(sid).expect("series id fits usize");
        let tracker = &mut self.series_trackers[pos];
        if tracker.observe(monotonic_ns, x) {
            if let Some(last) = tracker.intervals.last() {
                let (start, end) = (last.start_ns, last.end_ns);
                if let Some(slot) = self.active_triggers.iter_mut().find(|(id, _, _)| *id == sid) {
                    slot.1 = start;
                    slot.2 = end;
                } else {
                    self.active_triggers.push((sid, start, end));
                }
                if let Some(cur) = self.max_trigger_end_ns {
                    if end > cur {
                        self.max_trigger_end_ns = Some(end);
                    }
                }
            }
        }
        tracker.cap_intervals();
        self.evidence.update(*b"T");
        for part in [
            party.0.as_slice(),
            party.1.as_slice(),
            quantity.0.as_slice(),
            quantity.1.as_slice(),
        ] {
            self.evidence.update(
                u64::try_from(part.len())
                    .expect("series field length")
                    .to_le_bytes(),
            );
            self.evidence.update(part);
        }
        self.evidence.update(monotonic_ns.to_le_bytes());
        self.evidence.update(x.to_bits().to_le_bytes());
    }

    /// The feed skipped changes within one run. Bank what each window
    /// observed and restart its coverage at its socket's next publication.
    /// Open post-jump trigger intervals are archived under `gap_epoch` so
    /// unobserved time never dilutes conditional depletion rates.
    fn gap(&mut self) {
        let any_triggered = self.series_trackers.iter().any(|t| !t.intervals.is_empty());
        let epoch = self.gap_epoch;
        let mut closed = Vec::new();
        let mut closed_windows = Vec::new();
        let mut closed_cond = Vec::new();
        for (origin, books) in &mut self.books {
            let (u, w, c) = books.exposures(origin, epoch, any_triggered);
            closed.extend(u);
            closed_windows.extend(w);
            closed_cond.extend(c);
            for entries in books.registries.values_mut() {
                for window in entries.values_mut() {
                    window.reread = true;
                    window.events = 0;
                    window.cond_events.clear();
                }
            }
            for socket in books.sockets.values_mut() {
                socket.resumed = None;
            }
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        for (name, span) in closed_windows {
            self.bank_window(name, span);
        }
        for (key, events) in closed_cond {
            self.bank_cond_events(key, events);
        }
        for tracker in &mut self.series_trackers {
            tracker.archive_epoch(epoch);
        }
        self.active_triggers.clear();
        self.max_trigger_end_ns = Some(0);
        self.gap_epoch = self.gap_epoch.checked_add(1).expect("gap epoch fits u64");
        self.run_has_skipped = true;
        self.bump_bulk();
        self.evidence.update(b"G");
    }

    /// A gap of unstated extent: the stream identifiers may name other
    /// sockets afterwards, and the next stated discontinuity binds the run.
    pub(super) fn interrupt(&mut self) {
        self.close_all();
        self.run = None;
        self.run_has_skipped = false;
        self.stated.clear();
    }

    /// Whether a listing's lifecycle statement differs from the last it made.
    fn lifecycle_changed(&mut self, origin: &str, target: &Agreement, kind: &view::LifecycleKind, detail: &str) -> bool {
        use view::encoding::Encoded;
        let mut tag = Vec::new();
        kind.encode(&mut tag);
        let key = (origin.to_owned(), view::scoped_key(target.id()));
        if self.stated.get(&key).is_some_and(|(stated, said)| *stated == tag && said == detail) {
            return false;
        }
        self.stated.insert(key, (tag, detail.to_owned()));
        true
    }

    /// The windows' stream identifiers name nothing after this. Bank what
    /// they observed and close them all.
    fn close_all(&mut self) {
        let any_triggered = self.series_trackers.iter().any(|t| !t.intervals.is_empty());
        let epoch = self.gap_epoch;
        let mut closed = Vec::new();
        let mut closed_windows = Vec::new();
        let mut closed_cond = Vec::new();
        for (origin, books) in &self.books {
            let (u, w, c) = books.exposures(origin, epoch, any_triggered);
            closed.extend(u);
            closed_windows.extend(w);
            closed_cond.extend(c);
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        for (name, span) in closed_windows {
            self.bank_window(name, span);
        }
        for (key, events) in closed_cond {
            self.bank_cond_events(key, events);
        }
        self.books.clear();
        for tracker in &mut self.series_trackers {
            tracker.archive_epoch(epoch);
        }
        self.active_triggers.clear();
        self.max_trigger_end_ns = Some(0);
        self.gap_epoch = self.gap_epoch.checked_add(1).expect("gap epoch fits u64");
        self.bump_bulk();
        self.evidence.update(b"C");
    }

    /// What the change feed states it did not deliver. Nothing skipped keeps
    /// every window. A new run closes them; skipped changes within the run
    /// restart them. Says whether coverage was interrupted.
    pub(super) fn discontinuity(&mut self, run: u64, skipped: bool) -> bool {
        if self.run != Some(run) {
            self.close_all();
            self.run = Some(run);
            self.run_has_skipped = skipped;
            self.evidence.update(run.to_le_bytes());
            self.evidence.update([u8::from(skipped)]);
            return true;
        }
        if skipped {
            self.gap();
        }
        skipped
    }

    pub(super) fn run_has_skipped(&self) -> bool {
        self.run_has_skipped
    }

    /// A listing's end or lifecycle change: its history no longer describes it.
    fn retire(&mut self, origin: &str, listing: &Agreement) {
        let key = view::scoped_key(listing.id());
        let target = (origin.to_owned(), key.clone());
        let banked = self.banked.remove(&target).is_some();
        let win_removed = self.banked_windows.remove(&target).is_some();
        let cond_removed = self.cond_banked_events.remove(&target).is_some();
        let Some(books) = self.books.get_mut(origin) else {
            if banked || win_removed || cond_removed {
                self.mark_retired_dirty(target);
                self.identify(b'L', origin, Some(listing));
            }
            return;
        };
        if let Some(old) = books.remove(listing.id().registry(), listing.id().code()) {
            books.detach(old.stream, &key);
        } else if !banked && !win_removed && !cond_removed {
            return;
        }
        self.mark_retired_dirty(target);
        self.identify(b'L', origin, Some(listing));
    }

    /// An origin's maintenance: no book's history describes it afterwards.
    fn retire_origin(&mut self, origin: &str) {
        let mut banked_removed = false;
        if !self.banked.is_empty() {
            let low = (origin.to_owned(), (Vec::new(), Vec::new()));
            let doomed: Vec<_> = self
                .banked
                .range(low..)
                .take_while(|((o, _), _)| o == origin)
                .map(|(entry, _)| entry.clone())
                .collect();
            for entry in doomed {
                self.banked.remove(&entry);
                banked_removed = true;
            }
        }
        let mut win_removed = false;
        if !self.banked_windows.is_empty() {
            let low = (origin.to_owned(), (Vec::new(), Vec::new()));
            let doomed: Vec<_> = self
                .banked_windows
                .range(low..)
                .take_while(|((o, _), _)| o == origin)
                .map(|(entry, _)| entry.clone())
                .collect();
            for entry in doomed {
                self.banked_windows.remove(&entry);
                win_removed = true;
            }
        }
        let mut cond_removed = false;
        if !self.cond_banked_events.is_empty() {
            let low = (origin.to_owned(), (Vec::new(), Vec::new()));
            let doomed: Vec<_> = self
                .cond_banked_events
                .range(low..)
                .take_while(|((o, _), _)| o == origin)
                .map(|(entry, _)| entry.clone())
                .collect();
            for entry in doomed {
                self.cond_banked_events.remove(&entry);
                cond_removed = true;
            }
        }
        if self.books.remove(origin).is_some() || banked_removed || win_removed || cond_removed {
            self.bump_bulk();
            self.identify(b'O', origin, None);
        }
    }

    /// A socket closed: its books were observed through its last publication.
    fn retire_stream(&mut self, origin: &str, stream: u64) {
        let any_triggered = self.series_trackers.iter().any(|t| !t.intervals.is_empty());
        let epoch = self.gap_epoch;
        let mut closed = Vec::new();
        let mut closed_windows = Vec::new();
        let mut closed_cond = Vec::new();
        if let Some(books) = self.books.get_mut(origin) {
            let Some(socket) = books.sockets.get(&stream) else {
                return;
            };
            for (registry, code) in &socket.members {
                let window = books.registries.get(registry).and_then(|e| e.get(code)).expect("selected book");
                debug_assert_eq!(window.stream, stream);
                let through = if socket.epoch == window.epoch { socket.through.max(window.last) } else { window.last };
                if let Some((start, end)) = window.observed_bounds(Some(socket), through) {
                    let name = (origin.to_owned(), (registry.clone(), code.clone()));
                    closed.push((name.clone(), (window.events, end - start)));
                    if any_triggered {
                        closed_windows.push((name.clone(), (epoch, start, end)));
                    }
                    for &(series_id, count) in &window.cond_events {
                        if count > 0 {
                            closed_cond.push(((name.clone(), series_id), count));
                        }
                    }
                }
            }
            let socket = books.sockets.remove(&stream).expect("closing socket");
            for (registry, code) in socket.members {
                books.remove(&registry, &code).expect("selected book");
            }
        } else {
            return;
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        for (name, span) in closed_windows {
            self.bank_window(name, span);
        }
        for (key, events) in closed_cond {
            self.bank_cond_events(key, events);
        }
        self.bump_bulk();
        self.identify(b'S', origin, None);
        self.evidence.update(stream.to_le_bytes());
    }

    // Existing books update in place, without cloning the scoped key on every tick.
    pub(super) fn publish(&mut self, origin: &str, listing: &Agreement, epoch: u64, made: Made) {
        if self.max_trigger_end_ns.is_none() {
            self.sync_derived();
        }
        let Self {
            books: all_books,
            series_trackers,
            active_triggers,
            max_trigger_end_ns,
            change_seq,
            bulk_gen,
            dirty_log,
            ..
        } = self;
        let trigger_ceiling = match *max_trigger_end_ns {
            Some(ceiling) => ceiling,
            None => unreachable!("sync_derived populates max_trigger_end_ns"),
        };
        let books = match all_books.get_mut(origin) {
            Some(books) => books,
            None => all_books.entry(origin.to_owned()).or_default(),
        };
        let resumed = books
            .sockets
            .get(&made.stream_id)
            .filter(|s| s.epoch == epoch)
            .and_then(|s| s.resumed);
        let registry = listing.id().registry();
        let code = listing.id().code();
        let entries = match books.registries.get_mut(registry) {
            Some(entries) => entries,
            None => books.registries.entry(registry.to_owned()).or_default(),
        };
        let fresh = || Window {
            stream: made.stream_id,
            epoch,
            start: made.monotonic_ns,
            last: made.monotonic_ns,
            receipt: made.receipt,
            events: 0,
            reread: false,
            cond_events: Vec::new(),
            dirty_slot: 0,
            dirty_bulk: 0,
        };
        let next_stream = made.stream_id;
        let next_last = made.monotonic_ns;
        let next_receipt = made.receipt;
        let mark_window = |window: &mut Window,
                           change_seq: &mut u64,
                           bulk_gen: &mut u32,
                           dirty_log: &mut Vec<(u64, (String, Key))>| {
            *change_seq = change_seq.wrapping_add(1);
            let mark = bulk_gen.wrapping_add(1);
            if window.dirty_bulk == mark && window.dirty_slot != 0 {
                let idx = usize::try_from(window.dirty_slot - 1).expect("dirty slot fits usize");
                if let Some(entry) = dirty_log.get_mut(idx) {
                    entry.0 = *change_seq;
                    return;
                }
            }
            if dirty_log.len() < MAX_DIRTY_BOOKS {
                dirty_log.push((*change_seq, (origin.to_owned(), view::scoped_key(listing.id()))));
                window.dirty_bulk = mark;
                window.dirty_slot = u32::try_from(dirty_log.len()).expect("dirty slot fits u32");
            } else {
                *bulk_gen = bulk_gen.wrapping_add(1);
                dirty_log.clear();
            }
        };
        let prior = if let Some(old) = entries.get_mut(code) {
            let prior = old.stream;
            let mut counted = false;
            if old.stream == next_stream
                && old.epoch == epoch
                && old.last <= next_last
                && old.receipt <= next_receipt
            {
                if old.receipt == next_receipt {
                    return;
                }
                if old.reread {
                    old.cond_events.clear();
                    // Covered since its socket resumed; this change is the
                    // first counted in that span. On the resuming
                    // publication itself, coverage opens here.
                    match resumed.filter(|t| *t < next_last) {
                        Some(start) => {
                            old.start = start;
                            old.last = next_last;
                            old.receipt = next_receipt;
                            old.events = 1;
                            old.reread = false;
                            counted = true;
                        }
                        None => {
                            let (slot, bulk) = (old.dirty_slot, old.dirty_bulk);
                            *old = fresh();
                            old.dirty_slot = slot;
                            old.dirty_bulk = bulk;
                        }
                    }
                } else {
                    // Strictly increasing receipts bound the count by next_receipt.
                    old.last = next_last;
                    old.receipt = next_receipt;
                    old.events += 1;
                    old.reread = false;
                    counted = true;
                }
            } else {
                let (slot, bulk) = (old.dirty_slot, old.dirty_bulk);
                *old = fresh();
                old.dirty_slot = slot;
                old.dirty_bulk = bulk;
            }
            if counted && next_last <= trigger_ceiling {
                for &(sid, last_start, last_end) in active_triggers.iter() {
                    let active = if next_last > last_end {
                        false
                    } else if next_last >= last_start {
                        true
                    } else {
                        let pos = usize::try_from(sid).expect("series id fits usize");
                        series_trackers[pos].is_active_at(next_last)
                    };
                    if active {
                        match old.cond_events.iter_mut().find(|(id, _)| *id == sid) {
                            Some((_, count)) => *count += 1,
                            None => old.cond_events.push((sid, 1)),
                        }
                    }
                }
            }
            mark_window(old, change_seq, bulk_gen, dirty_log);
            Some(prior)
        } else {
            let mut window = fresh();
            mark_window(&mut window, change_seq, bulk_gen, dirty_log);
            entries.insert(code.to_owned(), window);
            None
        };
        if prior != Some(next_stream) {
            let key = view::scoped_key(listing.id());
            if let Some(prior) = prior {
                books.detach(prior, &key);
            }
            books
                .sockets
                .entry(next_stream)
                .or_default()
                .members
                .insert(key);
        }
        let socket = books.sockets.get_mut(&next_stream).expect("selected book");
        if socket.epoch != epoch || socket.resumed.is_none() {
            socket.resumed = Some(next_last);
        }
        socket.epoch = epoch;
        socket.through = next_last;
        self.identify(b'B', origin, Some(listing));
        for n in [next_stream, epoch, next_receipt, next_last] {
            self.evidence.update(n.to_le_bytes());
        }
    }

    fn resolved_window<'a>(
        &'a self,
        name: &(String, Key),
        books: &BookIndex,
    ) -> Option<(&'a Window, u64, u64)> {
        let origin = self.books.get(&name.0)?;
        let (registry, code) = &name.1;
        let window = origin.registries.get(registry)?.get(code)?;
        let socket = origin.sockets.get(&window.stream);
        let through = match books.clocks.continuity(name) {
            None if window.stream == 0 => window.last,
            Some((stream, epoch)) if (stream, epoch) == (window.stream, window.epoch) => {
                let socket = socket?;
                if socket.epoch != epoch {
                    return None;
                }
                socket.through
            }
            Some(_) | None => return None,
        };
        let (start, end) = window.observed_bounds(socket, through)?;
        Some((window, start, end))
    }

    fn pooled_cond(
        &self,
        name: &(String, Key),
        series_id: u32,
        tracker: &SeriesTracker,
        window: &Window,
        start: u64,
        end: u64,
    ) -> Option<Exposure> {
        let mut duration = tracker.overlap_ns(start, end);
        if let Some(banked) = self.banked_windows.get(name) {
            for &(ep, s, e) in banked {
                duration = duration.checked_add(tracker.overlap_in_epoch(self.gap_epoch, ep, s, e))?;
            }
        }
        if duration == 0 {
            return None;
        }
        let mut cur_events = 0u64;
        if let Some(&(_, n)) = window.cond_events.iter().find(|(id, _)| *id == series_id) {
            cur_events = n;
        }
        let mut banked_events = 0u64;
        if let Some(&(_, n)) = self
            .cond_banked_events
            .get(name)
            .and_then(|list| list.iter().find(|(id, _)| *id == series_id))
        {
            banked_events = n;
        }
        Some((cur_events.checked_add(banked_events)?, duration))
    }

    fn has_window(&self, name: &(String, Key)) -> bool {
        let Some(origin) = self.books.get(&name.0) else {
            return false;
        };
        let (registry, code) = &name.1;
        origin
            .registries
            .get(registry)
            .is_some_and(|entries| entries.contains_key(code))
    }

    fn resolve_quiet_book(
        &self,
        name: &(String, Key),
        books: &BookIndex,
    ) -> Option<(Exposure, (u64, u64))> {
        if !self.run_has_skipped || self.has_window(name) {
            return None;
        }
        let continuity = books.clocks.continuity(name);
        let socket = continuity.and_then(|(stream, epoch)| {
            let sock = self.books.get(&name.0)?.sockets.get(&stream)?;
            (sock.epoch == epoch).then_some(SocketWindow {
                resumed: sock.resumed,
                through: sock.through,
            })
        });
        resolve_quiet_unbroken_socket(continuity, books.clocks.own_observed(name), socket)
    }

    /// Count only a continuously observed span, pooled with the exposure the
    /// book showed before skipped changes. A direct read can be ahead of the
    /// ordered feed, but it cannot extend that feed's coverage.
    #[cfg(test)]
    pub(super) fn span(&self, name: &(String, Key), books: &BookIndex) -> Option<(u64, u64)> {
        if let Some((window, start, end)) = self.resolved_window(name, books) {
            let current = (window.events, end - start);
            return self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
                Some((events.checked_add(*e)?, duration.checked_add(*d)?))
            });
        }
        self.resolve_quiet_book(name, books).map(|(span, _)| span)
    }

    /// Unconditional span, worst-case active post-jump conditional span across `streams`
    /// at `now_ns`, and the resolved continuous observation endpoint `through`, reusing one lookup.
    pub(super) fn span_and_triggered(
        &self,
        name: &(String, Key),
        streams: &[SeriesKey],
        books: &BookIndex,
        now_ns: u64,
    ) -> (Option<Exposure>, Option<Exposure>, Option<u64>) {
        if let Some((window, start, end)) = self.resolved_window(name, books) {
            let current = (window.events, end - start);
            let uncond = self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
                Some((events.checked_add(*e)?, duration.checked_add(*d)?))
            });
            if streams.is_empty() || self.series_trackers.is_empty() {
                return (uncond, None, Some(end));
            }
            let triggered = depth::worst_triggered(streams.iter().filter_map(|series_key| {
                let sid = self.lookup_series_id(series_key)?;
                let pos = match usize::try_from(sid) {
                    Ok(p) => p,
                    Err(_) => return None,
                };
                let tracker = self.series_trackers.get(pos)?;
                if !tracker.is_active_at(now_ns) {
                    return None;
                }
                self.pooled_cond(name, sid, tracker, window, start, end)
            }));
            return (uncond, triggered, Some(end));
        }
        let Some((span, (start, end))) = self.resolve_quiet_book(name, books) else {
            return (None, None, None);
        };
        if streams.is_empty() || self.series_trackers.is_empty() {
            return (Some(span), None, Some(end));
        }
        let triggered = depth::worst_triggered(streams.iter().filter_map(|series_key| {
            let sid = self.lookup_series_id(series_key)?;
            let pos = match usize::try_from(sid) {
                Ok(p) => p,
                Err(_) => return None,
            };
            let tracker = self.series_trackers.get(pos)?;
            if !tracker.is_active_at(now_ns) {
                return None;
            }
            let duration = tracker.overlap_ns(start, end);
            (duration > 0).then_some((0, duration))
        }));
        (Some(span), triggered, Some(end))
    }

    /// Trigger intervals for every series that has experienced a jump in the current epoch.
    #[cfg(test)]
    pub(super) fn trigger_windows(&self) -> BTreeMap<SeriesKey, Vec<(u64, u64)>> {
        self.series_keys
            .iter()
            .zip(&self.series_trackers)
            .filter(|(_, tracker)| !tracker.intervals.is_empty())
            .map(|(key, tracker)| {
                (
                    key.clone(),
                    tracker
                        .intervals
                        .iter()
                        .map(|iv| (iv.start_ns, iv.end_ns))
                        .collect(),
                )
            })
            .collect()
    }

    fn bump_bulk(&mut self) {
        self.bulk_gen = self.bulk_gen.wrapping_add(1);
        self.dirty_log.clear();
        self.change_seq = self.change_seq.wrapping_add(1);
    }

    fn mark_retired_dirty(&mut self, name: (String, Key)) {
        self.change_seq = self.change_seq.wrapping_add(1);
        if self.dirty_log.len() < MAX_DIRTY_BOOKS {
            self.dirty_log.push((self.change_seq, name));
        } else {
            self.bump_bulk();
        }
    }

    pub(super) fn tracking(&self) -> (u32, u64) {
        (self.bulk_gen, self.change_seq)
    }

    pub(super) fn dirty_since(
        &self,
        bulk_gen: u32,
        since_seq: u64,
    ) -> Option<impl Iterator<Item = &(String, Key)> + '_> {
        if bulk_gen != self.bulk_gen {
            return None;
        }
        Some(
            self.dirty_log
                .iter()
                .filter(move |(seq, _)| *seq > since_seq)
                .map(|(_, name)| name),
        )
    }

    /// Every book key currently tracked by `Activity` (used only on cold `FillsSnapshot` build).
    pub(super) fn all_book_names(&self) -> Vec<(String, Key)> {
        let mut out = Vec::new();
        for (origin, books) in &self.books {
            for (registry, entries) in &books.registries {
                for code in entries.keys() {
                    out.push((origin.clone(), (registry.clone(), code.clone())));
                }
            }
        }
        out
    }

    /// Snapshot of all active socket coverage windows (`~123` entries across all venues).
    pub(super) fn socket_clocks(&self) -> SocketWindows {
        let mut out: SocketWindows = std::collections::HashMap::with_capacity(self.books.len());
        for (origin, books) in &self.books {
            let by_sock = out
                .entry(origin.clone())
                .or_insert_with(|| std::collections::HashMap::with_capacity(books.sockets.len()));
            for (&stream, socket) in &books.sockets {
                by_sock.insert(
                    (stream, socket.epoch),
                    SocketWindow {
                        resumed: socket.resumed,
                        through: socket.through,
                    },
                );
            }
        }
        out
    }

    /// Find one live sequenced representative book on `(origin, stream, epoch)` if a cached
    /// representative retired.
    pub(super) fn socket_member(
        &self,
        origin: &str,
        stream: u64,
        epoch: u64,
        books: &BookIndex,
    ) -> Option<(String, Key)> {
        let socket = self.books.get(origin)?.sockets.get(&stream)?;
        if socket.epoch != epoch {
            return None;
        }
        for key in &socket.members {
            let name = (origin.to_owned(), key.clone());
            if books.clocks.shared_clock(&name) == Some((stream, epoch)) {
                return Some(name);
            }
        }
        None
    }

    /// Factored trigger intervals for every series with jump intervals in the current epoch.
    pub(super) fn trigger_snapshot(&self) -> TriggerSnapshot {
        let mut index = BTreeMap::new();
        let mut sid_of_snap = Vec::new();
        let mut series = Vec::new();
        for (pos, (key, tracker)) in self.series_keys.iter().zip(&self.series_trackers).enumerate() {
            if tracker.intervals.is_empty() {
                continue;
            }
            let id = u32::try_from(series.len()).expect("series count fits u32");
            let raw_sid = u32::try_from(pos).expect("series id fits u32");
            index.insert(key.clone(), id);
            sid_of_snap.push(raw_sid);
            series.push(SeriesIntervals {
                current: tracker.intervals.clone(),
                archived: tracker.archived.clone(),
            });
        }
        TriggerSnapshot {
            current_epoch: self.gap_epoch,
            index,
            sid_of_snap,
            series,
        }
    }

    /// Per-book activity state for [`super::evidence::FillEvidence`], independent of socket ticks
    /// and trigger snapshots so unchanged books keep their entry across cuts.
    pub(super) fn book_window_evidence(&self, name: &(String, Key)) -> Option<BookWindow> {
        let origin = self.books.get(&name.0)?;
        let (registry, code) = &name.1;
        let window = origin.registries.get(registry)?.get(code)?;
        let banked = self.banked.get(name).copied();
        let banked_windows: Box<[BankedWindow]> = match self.banked_windows.get(name) {
            Some(ws) if !ws.is_empty() => ws.as_slice().into(),
            Some(_) | None => Box::default(),
        };
        let mut events_by_sid: Vec<(u32, u64)> = Vec::new();
        for &(sid, count) in &window.cond_events {
            if count > 0 {
                events_by_sid.push((sid, count));
            }
        }
        if let Some(per_book) = self.cond_banked_events.get(name) {
            for &(sid, count) in per_book {
                if count > 0 {
                    if let Some(slot) = events_by_sid.iter_mut().find(|(k, _)| *k == sid) {
                        if let Some(sum) = slot.1.checked_add(count) {
                            slot.1 = sum;
                        }
                    } else {
                        events_by_sid.push((sid, count));
                    }
                }
            }
        }
        events_by_sid.sort_unstable_by_key(|(sid, _)| *sid);
        Some(BookWindow {
            stream: window.stream,
            epoch: window.epoch,
            start: window.start,
            last: window.last,
            events: window.events,
            reread: window.reread,
            banked,
            banked_windows,
            cond_events: events_by_sid.into_boxed_slice(),
        })
    }
}

impl Fills {
    /// Observe the ordered feed before its book writes are coalesced. Every
    /// stamped observation extends the print flow's observed coverage.
    pub fn market_change(&mut self, change: &Observed) {
        match change {
            Observed::Book {
                origin,
                listing,
                top,
                made,
                depth,
                ..
            } => {
                self.flow.start(made.monotonic_ns);
                // Closing the selected socket can restore an older ladder.
                // A closure is no observation from the restored socket.
                if top.held && depth.stream_id == made.stream_id {
                    self.activity.publish(origin, listing, top.epoch, *made);
                } else {
                    self.activity.retire(origin, listing);
                }
            }
            Observed::Origin { origin, made, .. } => {
                self.flow.start(made.monotonic_ns);
                self.activity.retire_origin(origin);
            }
            Observed::Ended {
                origin, listing, made,
            }
            | Observed::Lifecycle {
                origin, listing, made, ..
            } => {
                self.flow.start(made.monotonic_ns);
                self.activity.retire(origin, listing);
            }
            Observed::Discontinuity { run, from, to } => {
                if self.activity.discontinuity(*run, from < to) {
                    self.flow.gap();
                    self.open.clear();
                }
            }
            Observed::Print { made, .. } => self.flow.start(made.monotonic_ns),
            Observed::Series(tick) => {
                self.flow.start(tick.made.monotonic_ns);
                let value = tick.unit.quantity(&tick.value);
                self.activity.series_tick(
                    &tick.name.party,
                    &tick.name.quantity,
                    tick.made.monotonic_ns,
                    &value,
                );
            }
        }
    }

    /// In tape-order shadow mode books arrive in transitions instead of
    /// shared cells. Only an accepted update of the selected book counts.
    pub fn transition_books(&mut self, folded: &Folded, transition: &Transition) {
        self.flow.start(transition.stamp.monotonic_ns);
        for op in &transition.ops {
            if let Op::RetireSessionBooks = op {
                self.interrupt();
            }
            if let Op::RetireSubscription {
                origin,
                listing,
                stream_id,
                ..
            } = op
            {
                let selected = self
                    .activity
                    .books
                    .get(origin)
                    .and_then(|books| books.registries.get(listing.id().registry()))
                    .and_then(|registry| registry.get(listing.id().code()));
                if selected.is_some_and(|window| window.stream == *stream_id) {
                    self.activity.retire(origin, listing);
                }
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                self.activity.retire_stream(origin, *stream_id);
            }
            let Some(event) = op.event() else { continue };
            if let Event::StreamTick {
                party,
                quantity,
                value,
                unit,
                ..
            } = event
            {
                let scaled = unit.quantity(value);
                self.activity.series_tick(
                    &view::scoped_key(party.id()),
                    &view::scoped_key(quantity.id()),
                    transition.stamp.monotonic_ns,
                    &scaled,
                );
            }
            if let Event::Maintenance { origin, .. } = event {
                self.activity.retire_origin(origin);
            }
            if let Event::LifecycleSignal { origin, target, kind, detail, .. } = event {
                if self.activity.lifecycle_changed(origin, target, kind, detail) {
                    self.activity.retire(origin, target);
                }
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let selected = folded.market.cell_of(origin, listing).and_then(|cell| {
                    match (&cell.book, &cell.top) {
                        (Some(book), _) => Some((book.stream_id, book.epoch, book.cut)),
                        (None, Some(top)) => Some((top.stream_id, top.epoch, top.cut)),
                        (None, None) => None,
                    }
                });
                let Some((stream_id, epoch, receipt)) = selected else {
                    self.activity.retire(origin, listing);
                    continue;
                };
                if receipt == transition.cut {
                    self.activity.publish(
                        origin,
                        listing,
                        epoch,
                        Made {
                            stream_id,
                            receipt,
                            monotonic_ns: transition.stamp.monotonic_ns,
                            wall_ns: transition.stamp.wall_ns,
                        },
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Scoped;

    #[test]
    fn range_prefix_retire_and_retire_origin_prune_exact_cond_banked_entries() {
        let agreement = |code: &[u8]| Agreement::of(Scoped::of(b"kalshi market", code));
        let series_a: SeriesKey = (
            (b"publisher".to_vec(), b"cf".to_vec()),
            (b"quantity".to_vec(), b"BRTI".to_vec()),
        );
        let series_b: SeriesKey = (
            (b"publisher".to_vec(), b"cf".to_vec()),
            (b"quantity".to_vec(), b"ETHUSD_RTI".to_vec()),
        );
        let mkt_a = agreement(b"KXBTC-A");
        let mkt_b = agreement(b"KXBTC-B");
        let k_a = view::scoped_key(mkt_a.id());
        let k_b = view::scoped_key(mkt_b.id());

        let mut act = Activity::default();
        let sid_a = act.intern_series(&series_a);
        let sid_b = act.intern_series(&series_b);
        act.banked.insert(("kalshi".into(), k_a.clone()), (1, 100));
        act.banked.insert(("kalshi".into(), k_b.clone()), (2, 200));
        act.banked.insert(("polymarket-us".into(), k_a.clone()), (3, 300));
        act.banked_windows.insert(("kalshi".into(), k_a.clone()), vec![(0, 10, 110)]);
        act.banked_windows.insert(("kalshi".into(), k_b.clone()), vec![(0, 10, 210)]);
        act.banked_windows.insert(("polymarket-us".into(), k_a.clone()), vec![(0, 10, 310)]);
        act.cond_banked_events.insert(
            ("kalshi".into(), k_a.clone()),
            vec![(sid_a, 1), (sid_b, 2)],
        );
        act.cond_banked_events.insert(
            ("kalshi".into(), k_b.clone()),
            vec![(sid_a, 3)],
        );
        act.cond_banked_events.insert(
            ("polymarket-us".into(), k_a.clone()),
            vec![(sid_a, 4)],
        );

        // Positive control: retire(kalshi, mkt_a) removes ONLY (kalshi, mkt_a)'s entries.
        let before_digest = act.digest();
        act.retire("kalshi", &mkt_a);
        assert_ne!(act.digest(), before_digest);
        assert!(!act.banked.contains_key(&("kalshi".into(), k_a.clone())));
        assert!(!act.banked_windows.contains_key(&("kalshi".into(), k_a.clone())));
        assert!(act.banked.contains_key(&("kalshi".into(), k_b.clone())));
        assert!(act.banked.contains_key(&("polymarket-us".into(), k_a.clone())));
        assert!(!act.cond_banked_events.contains_key(&("kalshi".into(), k_a.clone())));
        assert!(act
            .cond_banked_events
            .get(&("kalshi".into(), k_b.clone()))
            .is_some_and(|m| m.iter().any(|(id, _)| *id == sid_a)));
        assert!(act
            .cond_banked_events
            .get(&("polymarket-us".into(), k_a.clone()))
            .is_some_and(|m| m.iter().any(|(id, _)| *id == sid_a)));

        // Adversarial control: retiring an absent listing leaves evidence digest unchanged.
        let mid_digest = act.digest();
        act.retire("kalshi", &mkt_a);
        assert_eq!(act.digest(), mid_digest);

        // Positive control: retire_origin(kalshi) removes remaining kalshi entries and keeps polymarket-us.
        act.retire_origin("kalshi");
        assert_ne!(act.digest(), mid_digest);
        assert_eq!(act.banked.len(), 1);
        assert_eq!(act.banked_windows.len(), 1);
        assert!(act.banked.contains_key(&("polymarket-us".into(), k_a.clone())));
        assert_eq!(act.cond_banked_events.len(), 1);
        assert!(act
            .cond_banked_events
            .get(&("polymarket-us".into(), k_a))
            .is_some_and(|m| m.iter().any(|(id, _)| *id == sid_a)));
    }

    #[test]
    fn factored_gap_banking_avoids_cartesian_explosion_and_isolates_pre_gap_jumps() {
        let mut act = Activity::default();
        let series_a: SeriesKey = (
            (b"publisher".to_vec(), b"cf".to_vec()),
            (b"quantity".to_vec(), b"BRTI".to_vec()),
        );
        let series_b: SeriesKey = (
            (b"publisher".to_vec(), b"cf".to_vec()),
            (b"quantity".to_vec(), b"ETHUSD_RTI".to_vec()),
        );
        // Trigger both series at t = 100s (interval [100s, 105s]) in epoch 0.
        let sid_a = act.intern_series(&series_a);
        let sid_b = act.intern_series(&series_b);
        act.series_trackers[usize::try_from(sid_a).unwrap()].open_trigger(100_000_000_000);
        act.series_trackers[usize::try_from(sid_b).unwrap()].open_trigger(100_000_000_000);
        act.sync_derived();
        // Open 50 books on socket 7 at t = 90s; books 1..50 stay quiet during [100s, 105s] while
        // book 0 ticks at 101s and 102s (extending socket 7's `through = 102s` across all 50 books).
        for i in 0..50u64 {
            let listing = Agreement::of(Scoped::of(b"kalshi market", format!("M-{i}").as_bytes()));
            act.publish("kalshi", &listing, 1, Made { receipt: 1 + i * 2, stream_id: 7, wall_ns: 90_000_000_000, monotonic_ns: 90_000_000_000 });
        }
        let m0_listing = Agreement::of(Scoped::of(b"kalshi market", b"M-0"));
        act.publish("kalshi", &m0_listing, 1, Made { receipt: 200, stream_id: 7, wall_ns: 101_000_000_000, monotonic_ns: 101_000_000_000 });
        act.publish("kalshi", &m0_listing, 1, Made { receipt: 201, stream_id: 7, wall_ns: 102_000_000_000, monotonic_ns: 102_000_000_000 });
        // Gap at t = 102s: banked_windows is O(|books|) = 50, NOT 50 * 2 = 100, and
        // cond_banked_events only stores the 1 sparse book with non-zero counts!
        act.gap();
        assert_eq!(act.gap_epoch, 1);
        assert_eq!(act.banked_windows.len(), 50);
        assert_eq!(act.cond_banked_events.len(), 1);
        let m0 = ("kalshi".to_owned(), view::scoped_key(m0_listing.id()));
        assert_eq!(act.cond_banked_events[&m0].len(), 2);

        // Post-gap epoch 1: pre-gap [100s, 105s] must NOT be active at t = 103s!
        assert!(!act.series_trackers[usize::try_from(sid_a).unwrap()].is_active_at(103_000_000_000));
        // Trigger series_a again at t = 200s ([200s, 205s]) and confirm TriggerSnapshot pools
        // pre-gap [100s, 102s] (2s) + post-gap [200s, 203s] (3s) = 5s and 2 banked events!
        act.series_trackers[usize::try_from(sid_a).unwrap()].open_trigger(200_000_000_000);
        act.sync_derived();
        let snap = act.trigger_snapshot();
        let banked_a = act.cond_banked_events[&m0].iter().find(|(id, _)| *id == sid_a).unwrap().1;
        let cond_ev = vec![(sid_a, banked_a)];
        let pooled = snap.worst_triggered_raw(
            Some((190_000_000_000, 203_000_000_000)),
            &act.banked_windows[&m0],
            &cond_ev,
            &[series_a],
            203_000_000_000,
        );
        // 1 event on [101s] + 1 event on [102s] = 2 events in epoch 0; 2s (epoch 0) + 3s (epoch 1) = 5s!
        assert_eq!(pooled, Some((2, 5_000_000_000)));

        // Checkpoint round-trip + out-of-order monotonic timestamp control across streams:
        // saving and reloading `Activity` rebuilds derived `series_id_of`/`active_triggers`
        // lazily and preserves exact conditional counts even when a second book ticks inside
        // an earlier trigger interval while a later trigger interval is already open.
        act.series_trackers[usize::try_from(sid_a).unwrap()].open_trigger(220_000_000_000);
        let mut buf = Vec::new();
        crate::outcome::observation::checkpoint::Store::save(&act, &mut buf).unwrap();
        let mut restored: Activity =
            crate::outcome::observation::checkpoint::Store::load(&mut buf.as_slice()).unwrap();
        assert!(restored.max_trigger_end_ns.is_none());
        let m1 = Agreement::of(Scoped::of(b"kalshi market", b"M-1"));
        restored.publish("kalshi", &m1, 1, Made { receipt: 300, stream_id: 8, wall_ns: 199_000_000_000, monotonic_ns: 199_000_000_000 });
        // Tick inside the earlier [200s, 205s] interval (strictly before last_start = 220s).
        restored.publish("kalshi", &m1, 1, Made { receipt: 301, stream_id: 8, wall_ns: 202_000_000_000, monotonic_ns: 202_000_000_000 });
        // Tick outside any interval (210s) must NOT increment.
        restored.publish("kalshi", &m1, 1, Made { receipt: 302, stream_id: 8, wall_ns: 210_000_000_000, monotonic_ns: 210_000_000_000 });
        // Tick inside the latest [220s, 225s] interval must increment.
        restored.publish("kalshi", &m1, 1, Made { receipt: 303, stream_id: 8, wall_ns: 221_000_000_000, monotonic_ns: 221_000_000_000 });
        let win_m1 = &restored.books["kalshi"].registries[b"kalshi market".as_slice()][b"M-1".as_slice()];
        assert_eq!(win_m1.cond_events, vec![(sid_a, 2)]);
    }
}
