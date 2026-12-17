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
// classified(measured_machine): bound retained trigger intervals per series via lossless banking
const MAX_TRIGGER_INTERVALS: usize = 256;
// classified(measured_machine): hard cap on retained trigger intervals if an idle socket stalls
const HARD_MAX_TRIGGER_INTERVALS: usize = 1024;

#[derive(Clone, Copy, PartialEq, Eq)]
struct TriggerInterval {
    start_ns: u64,
    end_ns: u64,
    cum_before_ns: u64,
}

record!(TriggerInterval {
    start_ns,
    end_ns,
    cum_before_ns
});

#[derive(Clone, Default)]
struct SeriesTracker {
    /// Last continuously observed `(monotonic_ns, positive_value)`. Cleared on every gap so no
    /// return spans unobserved time.
    last: Option<(u64, f64)>,
    returns: u64,
    variance_per_s: f64,
    /// Disjoint, sorted, merged post-jump intervals `[start_ns, end_ns]` since the last gap.
    intervals: Vec<TriggerInterval>,
}

record!(SeriesTracker {
    last,
    returns,
    variance_per_s,
    intervals
});

impl SeriesTracker {
    /// Cumulative triggered nanoseconds in `(-inf, t]`.
    fn cum_triggered_ns(&self, t: u64) -> u64 {
        let idx = self.intervals.partition_point(|iv| iv.start_ns <= t);
        let Some(prev) = idx.checked_sub(1) else {
            return 0;
        };
        let iv = &self.intervals[prev];
        let clamped = if t < iv.end_ns { t } else { iv.end_ns };
        iv.cum_before_ns + (clamped - iv.start_ns)
    }

    /// Exact triggered nanoseconds overlapping continuously observed `[start_ns, through_ns]`.
    fn overlap_ns(&self, start_ns: u64, through_ns: u64) -> u64 {
        if through_ns <= start_ns || self.intervals.is_empty() {
            return 0;
        }
        self.cum_triggered_ns(through_ns) - self.cum_triggered_ns(start_ns)
    }

    /// Whether `t` lies inside any active post-jump trigger interval.
    fn is_active_at(&self, t: u64) -> bool {
        let idx = self.intervals.partition_point(|iv| iv.start_ns <= t);
        let Some(prev) = idx.checked_sub(1) else {
            return false;
        };
        t <= self.intervals[prev].end_ns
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

    fn retain_after(&mut self, cutoff: u64) {
        self.intervals.retain(|iv| iv.end_ns > cutoff);
        let mut cum = 0u64;
        for iv in &mut self.intervals {
            iv.cum_before_ns = cum;
            cum += iv.end_ns - iv.start_ns;
        }
    }
}

pub(super) fn interval_active_at(intervals: &[(u64, u64)], t: u64) -> bool {
    let idx = intervals.partition_point(|&(start_ns, _)| start_ns <= t);
    let Some(prev) = idx.checked_sub(1) else {
        return false;
    };
    t <= intervals[prev].1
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
    /// Changes on this book observed while a series' post-jump trigger window was active.
    cond_events: BTreeMap<SeriesKey, u64>,
    /// Optional per-series lower bound after a lossless interval flush.
    cond_starts: BTreeMap<SeriesKey, u64>,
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

    fn cond_observed(
        &self,
        series: &SeriesKey,
        tracker: &SeriesTracker,
        start: u64,
        through: u64,
    ) -> Option<Exposure> {
        let floor = match self.cond_starts.get(series) {
            Some(&s) if s > start => s,
            Some(_) | None => start,
        };
        let duration = tracker.overlap_ns(floor, through);
        let mut events = 0u64;
        if let Some(&n) = self.cond_events.get(series) {
            events = n;
        }
        (duration > 0).then_some((events, duration))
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
    Vec<(((String, Key), SeriesKey), Exposure)>,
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

    /// Every window's unconditional exposure and post-jump conditional exposures through its
    /// socket's last publication.
    fn exposures(
        &self,
        origin: &str,
        series: &BTreeMap<SeriesKey, SeriesTracker>,
    ) -> OriginExposures {
        let mut uncond = Vec::new();
        let mut cond = Vec::new();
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
                for (series_key, tracker) in series {
                    if let Some(exposure) = window.cond_observed(series_key, tracker, start, end) {
                        cond.push(((name.clone(), series_key.clone()), exposure));
                    }
                }
            }
        }
        (uncond, cond)
    }
}

#[derive(Clone, Default)]
pub(super) struct Activity {
    books: BTreeMap<String, Origin>,
    /// Exposure each book showed before skipped changes or a closed socket.
    banked: BTreeMap<(String, Key), Exposure>,
    /// Post-jump conditional exposure each book showed per series before skipped changes or close.
    cond_banked: BTreeMap<((String, Key), SeriesKey), Exposure>,
    /// Online causal volatility-normalized jump trackers per publisher truth series.
    series: BTreeMap<SeriesKey, SeriesTracker>,
    /// The capture run whose stream identifiers the windows name.
    run: Option<u64>,
    /// The lifecycle each listing last stated in tape order, as encoded kind
    /// and detail. A venue restates an unchanged lifecycle with its books; as
    /// in the market cells, only a different statement is a change. Never
    /// persisted: the cells path does not hold it, and after a restore the
    /// first statement retires the window, as a fresh socket's does.
    pub(super) stated: BTreeMap<(String, Key), (Vec<u8>, String)>,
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
    cond_events,
    cond_starts
});
record!(Activity {
    books,
    banked,
    cond_banked,
    series,
    run,
    evidence;
    derive stated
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

    fn bank_cond(&mut self, key: ((String, Key), SeriesKey), (events, duration): Exposure) {
        let held = self.cond_banked.entry(key.clone()).or_default();
        if let (Some(e), Some(d)) = (held.0.checked_add(events), held.1.checked_add(duration)) {
            *held = (e, d);
        } else {
            self.cond_banked.remove(&key);
        }
    }

    /// Observe one publisher series tick, detecting volatility-normalized jumps strictly from
    /// prior causal variance and bounding retained trigger intervals losslessly.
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
        let series_key = (party.clone(), quantity.clone());
        let need_flush = {
            let tracker = self.series.entry(series_key.clone()).or_default();
            tracker.observe(monotonic_ns, x);
            tracker.intervals.len() > MAX_TRIGGER_INTERVALS
        };
        if need_flush {
            self.flush_series(&series_key);
        }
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

    fn flush_series(&mut self, series_key: &SeriesKey) {
        let mut min_through = u64::MAX;
        for origin_books in self.books.values() {
            for entries in origin_books.registries.values() {
                for window in entries.values() {
                    let socket = origin_books.sockets.get(&window.stream);
                    let through = socket
                        .filter(|s| window.stream != 0 && s.epoch == window.epoch)
                        .map(|s| s.through)
                        .into_iter()
                        .fold(window.last, u64::max);
                    if through < min_through {
                        min_through = through;
                    }
                }
            }
        }
        let Some(tracker) = self.series.get(series_key) else {
            return;
        };
        let mut cutoff = min_through;
        let dropped = tracker.intervals.iter().filter(|iv| iv.end_ns <= cutoff).count();
        if dropped == 0 {
            if tracker.intervals.len() <= HARD_MAX_TRIGGER_INTERVALS {
                return;
            }
            let keep_from = tracker.intervals.len() - MAX_TRIGGER_INTERVALS;
            cutoff = tracker.intervals[keep_from - 1].end_ns;
        }
        let mut banked = Vec::new();
        for (origin, origin_books) in &mut self.books {
            for (registry, entries) in &mut origin_books.registries {
                for (code, window) in entries {
                    let socket = origin_books.sockets.get(&window.stream);
                    let through = socket
                        .filter(|s| window.stream != 0 && s.epoch == window.epoch)
                        .map(|s| s.through)
                        .into_iter()
                        .fold(window.last, u64::max);
                    if let Some((start, end)) = window.observed_bounds(socket, through) {
                        if let Some(exposure) = window.cond_observed(series_key, tracker, start, end) {
                            banked.push((
                                ((origin.clone(), (registry.clone(), code.clone())), series_key.clone()),
                                exposure,
                            ));
                        }
                        window.cond_events.remove(series_key);
                        window.cond_starts.insert(series_key.clone(), end);
                    }
                }
            }
        }
        for (key, exposure) in banked {
            self.bank_cond(key, exposure);
        }
        if let Some(tracker) = self.series.get_mut(series_key) {
            tracker.retain_after(cutoff);
        }
    }

    /// The feed skipped changes within one run. Bank what each window
    /// observed and restart its coverage at its socket's next publication.
    /// Open post-jump trigger intervals terminate strictly at the gap so
    /// unobserved time never dilutes conditional depletion rates.
    fn gap(&mut self) {
        let mut closed = Vec::new();
        let mut closed_cond = Vec::new();
        for (origin, books) in &mut self.books {
            let (u, c) = books.exposures(origin, &self.series);
            closed.extend(u);
            closed_cond.extend(c);
            for entries in books.registries.values_mut() {
                for window in entries.values_mut() {
                    window.reread = true;
                    window.events = 0;
                    window.cond_events.clear();
                    window.cond_starts.clear();
                }
            }
            for socket in books.sockets.values_mut() {
                socket.resumed = None;
            }
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        for (key, exposure) in closed_cond {
            self.bank_cond(key, exposure);
        }
        for tracker in self.series.values_mut() {
            tracker.last = None;
            tracker.intervals.clear();
        }
        self.evidence.update(b"G");
    }

    /// A gap of unstated extent: the stream identifiers may name other
    /// sockets afterwards, and the next stated discontinuity binds the run.
    pub(super) fn interrupt(&mut self) {
        self.close_all();
        self.run = None;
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
        let mut closed = Vec::new();
        let mut closed_cond = Vec::new();
        for (origin, books) in &self.books {
            let (u, c) = books.exposures(origin, &self.series);
            closed.extend(u);
            closed_cond.extend(c);
        }
        for (name, exposure) in closed {
            self.bank(name, exposure);
        }
        for (key, exposure) in closed_cond {
            self.bank_cond(key, exposure);
        }
        self.books.clear();
        for tracker in self.series.values_mut() {
            tracker.last = None;
            tracker.intervals.clear();
        }
        self.evidence.update(b"C");
    }

    /// What the change feed states it did not deliver. Nothing skipped keeps
    /// every window. A new run closes them; skipped changes within the run
    /// restart them. Says whether coverage was interrupted.
    pub(super) fn discontinuity(&mut self, run: u64, skipped: bool) -> bool {
        if self.run != Some(run) {
            self.close_all();
            self.run = Some(run);
            self.evidence.update(run.to_le_bytes());
            return true;
        }
        if skipped {
            self.gap();
        }
        skipped
    }

    /// A listing's end or lifecycle change: its history no longer describes it.
    fn retire(&mut self, origin: &str, listing: &Agreement) {
        let key = view::scoped_key(listing.id());
        let target = (origin.to_owned(), key.clone());
        let banked = self.banked.remove(&target).is_some();
        let mut cond_removed = false;
        if !self.cond_banked.is_empty() {
            let low = (
                target.clone(),
                ((Vec::new(), Vec::new()), (Vec::new(), Vec::new())),
            );
            let doomed: Vec<_> = self
                .cond_banked
                .range(low..)
                .take_while(|((book, _), _)| *book == target)
                .map(|(entry, _)| entry.clone())
                .collect();
            for entry in doomed {
                self.cond_banked.remove(&entry);
                cond_removed = true;
            }
        }
        let Some(books) = self.books.get_mut(origin) else {
            if banked || cond_removed {
                self.identify(b'L', origin, Some(listing));
            }
            return;
        };
        if let Some(old) = books.remove(listing.id().registry(), listing.id().code()) {
            books.detach(old.stream, &key);
        } else if !banked && !cond_removed {
            return;
        }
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
        let mut cond_removed = false;
        if !self.cond_banked.is_empty() {
            let low = (
                (origin.to_owned(), (Vec::new(), Vec::new())),
                ((Vec::new(), Vec::new()), (Vec::new(), Vec::new())),
            );
            let doomed: Vec<_> = self
                .cond_banked
                .range(low..)
                .take_while(|(((o, _), _), _)| o == origin)
                .map(|(entry, _)| entry.clone())
                .collect();
            for entry in doomed {
                self.cond_banked.remove(&entry);
                cond_removed = true;
            }
        }
        if self.books.remove(origin).is_some() || banked_removed || cond_removed {
            self.identify(b'O', origin, None);
        }
    }

    /// A socket closed: its books were observed through its last publication.
    fn retire_stream(&mut self, origin: &str, stream: u64) {
        let mut closed = Vec::new();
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
                    for (series_key, tracker) in &self.series {
                        if let Some(exposure) = window.cond_observed(series_key, tracker, start, end) {
                            closed_cond.push(((name.clone(), series_key.clone()), exposure));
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
        for (key, exposure) in closed_cond {
            self.bank_cond(key, exposure);
        }
        self.identify(b'S', origin, None);
        self.evidence.update(stream.to_le_bytes());
    }

    // Existing books update in place, without cloning the scoped key on every tick.
    pub(super) fn publish(&mut self, origin: &str, listing: &Agreement, epoch: u64, made: Made) {
        let Self { books: all_books, series, .. } = self;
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
            cond_events: BTreeMap::new(),
            cond_starts: BTreeMap::new(),
        };
        let next_stream = made.stream_id;
        let next_last = made.monotonic_ns;
        let next_receipt = made.receipt;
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
                    old.cond_starts.clear();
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
                        None => *old = fresh(),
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
                *old = fresh();
            }
            if counted {
                for (series_key, tracker) in series.iter() {
                    if tracker.is_active_at(next_last) {
                        *old.cond_events.entry(series_key.clone()).or_default() += 1;
                    }
                }
            }
            Some(prior)
        } else {
            entries.insert(code.to_owned(), fresh());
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
                socket.through.min(books.observed(name)?)
            }
            Some(_) | None => return None,
        };
        let (start, end) = window.observed_bounds(socket, through)?;
        Some((window, start, end))
    }

    fn pooled_cond(
        &self,
        name: &(String, Key),
        series_key: &SeriesKey,
        window: &Window,
        start: u64,
        end: u64,
    ) -> Option<Exposure> {
        let tracker = self.series.get(series_key)?;
        let current = window.cond_observed(series_key, tracker, start, end);
        let banked = self.cond_banked.get(&(name.clone(), series_key.clone())).copied();
        match (current, banked) {
            (Some((ce, cd)), Some((be, bd))) => Some((ce.checked_add(be)?, cd.checked_add(bd)?)),
            (Some(c), None) => Some(c),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    }

    /// Count only a continuously observed span, pooled with the exposure the
    /// book showed before skipped changes. A direct read can be ahead of the
    /// ordered feed, but it cannot extend that feed's coverage.
    #[cfg(test)]
    pub(super) fn span(&self, name: &(String, Key), books: &BookIndex) -> Option<(u64, u64)> {
        let (window, start, end) = self.resolved_window(name, books)?;
        let current = (window.events, end - start);
        self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
            Some((events.checked_add(*e)?, duration.checked_add(*d)?))
        })
    }

    /// Unconditional span and worst-case active post-jump conditional span across `streams`
    /// at `now_ns`, reusing one book-window lookup.
    pub(super) fn span_and_triggered(
        &self,
        name: &(String, Key),
        streams: &[SeriesKey],
        books: &BookIndex,
        now_ns: u64,
    ) -> (Option<Exposure>, Option<Exposure>) {
        let Some((window, start, end)) = self.resolved_window(name, books) else {
            return (None, None);
        };
        let current = (window.events, end - start);
        let uncond = self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
            Some((events.checked_add(*e)?, duration.checked_add(*d)?))
        });
        if streams.is_empty() || self.series.is_empty() {
            return (uncond, None);
        }
        let triggered = depth::worst_triggered(streams.iter().filter_map(|series_key| {
            let tracker = self.series.get(series_key)?;
            if !tracker.is_active_at(now_ns) {
                return None;
            }
            self.pooled_cond(name, series_key, window, start, end)
        }));
        (uncond, triggered)
    }

    /// Trigger intervals for every series that has experienced a jump since the last gap.
    pub(super) fn trigger_windows(&self) -> BTreeMap<SeriesKey, Vec<(u64, u64)>> {
        self.series
            .iter()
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

    /// Unconditional span and per-series conditional exposures for `FillEvidence`, doing zero
    /// allocations when no series holds active trigger intervals.
    pub(super) fn span_and_cond_for(
        &self,
        name: &(String, Key),
        books: &BookIndex,
        triggers: &BTreeMap<SeriesKey, Vec<(u64, u64)>>,
    ) -> (Option<Exposure>, Box<[(SeriesKey, Exposure)]>) {
        let Some((window, start, end)) = self.resolved_window(name, books) else {
            return (None, Box::default());
        };
        let current = (window.events, end - start);
        let uncond = self.banked.get(name).into_iter().try_fold(current, |(events, duration), (e, d)| {
            Some((events.checked_add(*e)?, duration.checked_add(*d)?))
        });
        if triggers.is_empty() {
            return (uncond, Box::default());
        }
        let cond: Vec<_> = triggers
            .keys()
            .filter_map(|series_key| {
                self.pooled_cond(name, series_key, window, start, end)
                    .map(|exp| (series_key.clone(), exp))
            })
            .collect();
        (uncond, cond.into_boxed_slice())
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
        act.banked.insert(("kalshi".into(), k_a.clone()), (1, 100));
        act.banked.insert(("kalshi".into(), k_b.clone()), (2, 200));
        act.banked.insert(("polymarket-us".into(), k_a.clone()), (3, 300));
        act.cond_banked.insert((("kalshi".into(), k_a.clone()), series_a.clone()), (1, 10));
        act.cond_banked.insert((("kalshi".into(), k_a.clone()), series_b.clone()), (2, 20));
        act.cond_banked.insert((("kalshi".into(), k_b.clone()), series_a.clone()), (3, 30));
        act.cond_banked.insert((("polymarket-us".into(), k_a.clone()), series_a.clone()), (4, 40));

        // Positive control: retire(kalshi, mkt_a) removes ONLY (kalshi, mkt_a)'s entries.
        let before_digest = act.digest();
        act.retire("kalshi", &mkt_a);
        assert_ne!(act.digest(), before_digest);
        assert!(!act.banked.contains_key(&("kalshi".into(), k_a.clone())));
        assert!(act.banked.contains_key(&("kalshi".into(), k_b.clone())));
        assert!(act.banked.contains_key(&("polymarket-us".into(), k_a.clone())));
        assert!(!act.cond_banked.contains_key(&(("kalshi".into(), k_a.clone()), series_a.clone())));
        assert!(!act.cond_banked.contains_key(&(("kalshi".into(), k_a.clone()), series_b.clone())));
        assert!(act.cond_banked.contains_key(&(("kalshi".into(), k_b.clone()), series_a.clone())));
        assert!(act.cond_banked.contains_key(&(("polymarket-us".into(), k_a.clone()), series_a.clone())));

        // Adversarial control: retiring an absent listing leaves evidence digest unchanged.
        let mid_digest = act.digest();
        act.retire("kalshi", &mkt_a);
        assert_eq!(act.digest(), mid_digest);

        // Positive control: retire_origin(kalshi) removes remaining kalshi entries and keeps polymarket-us.
        act.retire_origin("kalshi");
        assert_ne!(act.digest(), mid_digest);
        assert_eq!(act.banked.len(), 1);
        assert!(act.banked.contains_key(&("polymarket-us".into(), k_a.clone())));
        assert_eq!(act.cond_banked.len(), 1);
        assert!(act.cond_banked.contains_key(&(("polymarket-us".into(), k_a), series_a)));
    }
}
