//! Custody and the sockets publish independently. The ledger chain names
//! one prefix. Each market input keeps its own publication and both clocks.
use super::{hex, prediction, Tally};
use intake::{
    bus::join::Follower,
    markets::{LiveCellDiff, MarketCursor, Markets, Observed},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    path::Path,
    sync::{atomic::AtomicBool, Arc},
    time::Duration,
};
use tape::shm::changes::Made;
use view::{scoped_key, Stamp};

pub(super) use intake::markets::PublicationRun as Run;

#[path = "market/coordinates.rs"]
mod coordinates;

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct Drain {
    pub cut: u64,
    pub end: u64,
    #[serde(with = "coordinates")]
    pub runs: Vec<Run>,
    // Cell reads may see a newer write than the changes feed. Identify
    // the contributing tape frames independently of physical slot numbers.
    #[serde(with = "coordinates")]
    pub reads: Vec<Coordinate>,
    pub read_digest: String,
    pub change_digest: Option<String>,
    pub depth_pages: u64,
}

// Retaining a read only takes a reference to each immutable drain. The
// consumer and checkpoint writer see precisely the ordinary sequence of
// Drain records on the wire.
mod schedule {
    use super::{Arc, Deserialize, Drain};
    pub fn serialize<S: serde::Serializer>(
        drains: &[Arc<Drain>], serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(drains.iter().map(Arc::as_ref))
    }
    pub fn deserialize<'de, D: serde::Deserializer<'de>>(
        input: D,
    ) -> Result<Vec<Arc<Drain>>, D::Error> {
        Ok(Vec::<Drain>::deserialize(input)?.into_iter().map(Arc::new).collect())
    }
}

/// Physical slot, source receipt and stream. The digest commits the
/// corresponding ordered logical reads, including duplicates.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct Coordinate(pub u32, pub u64, pub u64);

fn commit_reads(reads: &[intake::markets::CellWitness]) -> (Vec<Coordinate>, String) {
    let mut hash = tape::sha256::Sha256::new();
    hash.update(b"semarb:market:ordered-reads:v1");
    let mut coordinates = Vec::with_capacity(reads.len());
    for read in reads {
        coordinates.push(Coordinate(read.slot, read.receipt, read.stream_id));
        hash.update(&read.identity);
        hash.update(&read.stream_id.to_le_bytes());
        match read.epoch {
            Some(epoch) => {
                hash.update(&[1]);
                hash.update(&epoch.to_le_bytes());
            }
            None => hash.update(&[0]),
        }
        hash.update(&read.sequence.to_le_bytes());
        hash.update(&read.receipt.to_le_bytes());
        hash.update(&read.monotonic_ns.to_le_bytes());
        hash.update(&read.digest);
    }
    (coordinates, hex(&hash.finalize()))
}

fn is_false(value: &bool) -> bool {
    !*value
}

/// One live SHM cell read ahead of the background empirical fold's `<ring>.changes` cursor.
/// Carries its deterministic 32-byte descriptor hash (`identity`) so cold replay resolves the
/// exact book or series independent of physical slot numbering.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct LiveCellEntry {
    pub slot: u32,
    pub receipt: u64,
    pub stream_id: u64,
    pub identity: String,
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_series: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub masked: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub ended: bool,
}

/// Decision-boundary commitment to live SHM `Cells` synced directly by the hot decision loop
/// ahead of `schedule`'s `<ring>.changes` cursor (`None` when empirical drain is caught up).
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct LiveCellsRead {
    pub entries: Vec<LiveCellEntry>,
    pub read_digest: String,
    pub last_ns: u64,
}

pub(super) fn commit_live_cells(diffs: &[LiveCellDiff]) -> Option<LiveCellsRead> {
    if diffs.is_empty() {
        return None;
    }
    let witnesses: Vec<_> = diffs.iter().map(|d| d.witness.clone()).collect();
    let (_, read_digest) = commit_reads(&witnesses);
    let mut last_ns = 0u64;
    let mut entries = Vec::with_capacity(diffs.len());
    for diff in diffs {
        last_ns = last_ns.max(diff.witness.monotonic_ns);
        entries.push(LiveCellEntry {
            slot: diff.witness.slot,
            receipt: diff.witness.receipt,
            stream_id: diff.witness.stream_id,
            identity: hex(&diff.witness.identity),
            is_series: diff.is_series,
            masked: diff.masked,
            ended: diff.ended,
        });
    }
    Some(LiveCellsRead {
        entries,
        read_digest,
        last_ns,
    })
}

pub(super) fn verify_live_cells(
    witnesses: &[intake::markets::CellWitness],
    cited: &LiveCellsRead,
) -> Result<(), String> {
    if witnesses.len() != cited.entries.len() {
        return Err(format!(
            "live cells count differs: replayed {}, cited {}",
            witnesses.len(),
            cited.entries.len()
        ));
    }
    let (_, digest) = commit_reads(witnesses);
    if digest != cited.read_digest {
        return Err("live cells read digest mismatch".into());
    }
    let mut last_ns = 0u64;
    for witness in witnesses {
        last_ns = last_ns.max(witness.monotonic_ns);
    }
    if last_ns != cited.last_ns {
        return Err(format!(
            "live cells monotonic stamp differs: replayed {last_ns}, cited {}",
            cited.last_ns
        ));
    }
    Ok(())
}

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct Read {
    run: u64,
    begin: u64,
    end: u64,
    wall_ns: u64,
    monotonic_ns: u64,
    observations: String,
    last_receipt: Option<u64>,
    #[serde(with = "schedule")]
    pub schedule: Vec<Arc<Drain>>,
    gaps: Vec<(u64, u64, u64)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub live_cells: Option<LiveCellsRead>,
}

impl Read {
    pub(super) fn run(&self) -> u64 {
        self.run
    }

    pub(super) fn wall_ns(&self) -> u64 {
        self.wall_ns
    }

    pub(super) fn monotonic_ns(&self) -> u64 {
        self.monotonic_ns
    }

    pub(super) fn at(&self, custody: Stamp) -> Result<Stamp, String> {
        if self.monotonic_ns < custody.monotonic_ns || self.wall_ns == 0 || self.end < self.begin {
            return Err("valuation clock or market cursor regressed".into());
        }
        Ok(Stamp {
            wall_ns: self.wall_ns,
            monotonic_ns: self.monotonic_ns,
        })
    }
}

pub(super) struct Feed {
    pub(super) source: Markets,
    begin: u64,
    run: u64,
    latest: Option<u64>,
    last_ns: u64,
    pending: Option<(u64, u64, usize, usize)>,
    schedule: Vec<Arc<Drain>>,
    gaps: Vec<(u64, u64, u64)>,
    dirty_series_ticks: std::collections::BTreeSet<view::state::StreamTickKey>,
    dirty_series_full: bool,
}

/// Everything since the last acknowledged read travels with the delivered
/// cell versions. Drains that arrived during a solve belong to its successor.
#[derive(Serialize, Deserialize)]
pub(super) struct Retained {
    cursor: MarketCursor,
    begin: u64,
    latest: Option<u64>,
    last_ns: u64,
    #[serde(with = "schedule")]
    schedule: Vec<Arc<Drain>>,
    gaps: Vec<(u64, u64, u64)>,
}

impl Retained {
    pub(super) fn position(&self) -> (u64, u64) {
        self.cursor.position()
    }

    /// Resume at the books the cells hold now. The first overlay states the
    /// discontinuity and reads every cell again. Market history after this
    /// checkpoint is never reconstructed on a restart; it remains on the
    /// tape for offline replay and audit.
    pub(super) fn attach(self, ring: &Path, next: u64) -> Result<Feed, String> {
        let (run, end) = self.position();
        let mut previous = self.begin;
        let mut cut = 0;
        for drain in &self.schedule {
            if drain.cut < cut || drain.cut > next || drain.end < previous {
                return Err("checkpoint market drain outside its receipt interval".into());
            }
            cut = drain.cut;
            previous = drain.end;
        }
        if previous != end || self.gaps.iter().any(|&(writer, from, to)| {
            writer != run || from > to || to > end
        }) {
            return Err("checkpoint market schedule differs from its cursor".into());
        }
        // The first overlay states exactly what this checkpoint missed:
        // nothing when no change was published since it.
        let source = Markets::open_after(ring, run, end)
            .map_err(|e| format!("live market after {run}/{end}: {e}"))?;
        Ok(Feed {
            begin: source.position(),
            source,
            run,
            latest: self.latest,
            last_ns: self.last_ns,
            pending: None,
            // Every retained drain was acknowledged with this checkpoint.
            // The first overlay supersedes them with what the cells hold now.
            schedule: Vec::new(),
            gaps: self.gaps,
            dirty_series_ticks: std::collections::BTreeSet::new(),
            dirty_series_full: true,
        })
    }
}

// Replay creates its own mappings. A publisher can intern unrelated
// descriptors before the first copied cell. Require a bijection for the
// entire run and check the original read order and logical identities.
#[derive(Default)]
pub(super) struct ReplaySlots {
    recorded: BTreeMap<u32, u32>,
    local: BTreeMap<u32, u32>,
}

impl ReplaySlots {
    pub(super) fn align_slot(&mut self, local: u32, recorded: u32) -> Result<(), String> {
        if *self.recorded.entry(recorded).or_insert(local) != local
            || *self.local.entry(local).or_insert(recorded) != recorded
        {
            return Err("inconsistent market cell mapping".into());
        }
        Ok(())
    }

    fn align(&mut self, actual: &mut [Arc<Drain>], cited: &[Arc<Drain>]) -> Result<(), String> {
        for (drain, expected) in actual.iter_mut().zip(cited) {
            drain.verify_images(expected)?;
            let drain = Arc::make_mut(drain);
            for (Coordinate(local, ..), Coordinate(recorded, ..)) in drain.reads.iter_mut().zip(&expected.reads) {
                self.align_slot(*local, *recorded)?;
                *local = *recorded;
            }
        }
        Ok(())
    }
}

impl Drain {
    fn verify_images(&self, expected: &Self) -> Result<(), String> {
        if self.change_digest != expected.change_digest {
            return Err(format!("market event history differs at {}", self.end));
        }
        if self.read_digest != expected.read_digest {
            return Err(format!("market cell revisions differ at {}", self.end));
        }
        Ok(())
    }
}

/// Preemption and slice budget for the background empirical accumulator thread.
pub(super) struct DrainBudget<'a> {
    pub max_entries: usize,
    pub max_duration: Duration,
    pub yield_flag: Option<&'a AtomicBool>,
}

impl Feed {
    pub(super) fn verify_overlay(&self, cited: &Drain) -> Result<(), String> {
        self.schedule.last().ok_or("missing replay overlay")?.verify_images(cited)
    }

    pub(super) fn retain(&self) -> Result<Retained, String> {
        Ok(Retained {
            cursor: self.source.checkpoint()?,
            begin: self.begin,
            latest: self.latest,
            last_ns: self.last_ns,
            schedule: self.schedule.clone(),
            gaps: self.gaps.clone(),
        })
    }

    pub(super) fn open(ring: &Path) -> Result<Self, String> {
        let source = Markets::open_oldest(ring).map_err(|e| format!("market changes: {e}"))?;
        Ok(Self::from_source(source))
    }

    /// The live market: the cells as they are now. Its first overlay states
    /// what was published after `start` that this reader did not see, and
    /// reads every cell. A gap later on is stated the same way. Recorded
    /// market history is never read on the live path.
    pub(super) fn live(ring: &Path, run: u64, start: u64) -> Result<Self, String> {
        let source = Markets::open_after(ring, run, start)
            .map_err(|e| format!("live market after {run}/{start}: {e}"))?;
        Ok(Self::from_source(source))
    }

    #[cfg(test)]
    pub(super) fn follow(ring: &Path, tape: &Path, start: u64) -> Result<Self, String> {
        let source = Markets::ordered(ring, tape, start).map_err(|e| format!("ordered market changes: {e:?}"))?;
        Ok(Self::from_source(source))
    }

    fn from_source(source: Markets) -> Self {
        Self {
            schedule: Vec::new(),
            pending: None,
            begin: source.position(),
            run: source.run(),
            source,
            latest: None,
            last_ns: 0,
            gaps: Vec::new(),
            dirty_series_ticks: std::collections::BTreeSet::new(),
            dirty_series_full: true,
        }
    }

    pub(super) fn take_dirty_series_ticks(
        &mut self,
    ) -> (bool, std::collections::BTreeSet<view::state::StreamTickKey>) {
        let full = std::mem::take(&mut self.dirty_series_full);
        let keys = std::mem::take(&mut self.dirty_series_ticks);
        (full, keys)
    }

    pub(super) fn clear_dirty_series_ticks(&mut self) {
        self.dirty_series_full = false;
        self.dirty_series_ticks.clear();
    }

    /// Bounded slow-path empirical drain executed on the dedicated background `empirical` thread:
    /// advances `market` + `prediction::{obs, fills, rewards}` across at most `budget.max_entries`
    /// entries or `budget.max_duration` wall time (yielding early at the next whole-receipt
    /// boundary if `budget.yield_flag` is raised), returning `(changed, reread, has_more)`.
    pub(super) fn drain_bounded(
        &mut self,
        market: &mut view::Market,
        grids: &desk::outcome::reward::RewardGridSnapshot,
        prediction: &mut prediction::State,
        cut: u64,
        budget: DrainBudget<'_>,
    ) -> Result<(bool, bool, bool), String> {
        let previous_gaps = self.gaps.len();
        let mut latest = self.latest;
        let mut last_ns = self.last_ns;
        let mut record = |made: Made| {
            latest = latest.max(Some(made.receipt));
            last_ns = last_ns.max(made.monotonic_ns);
        };
        let overlaid = prediction.obs.overlay_bounded(
            market,
            &mut self.source,
            budget.max_entries,
            budget.max_duration,
            budget.yield_flag,
            |change| {
                prediction.fills.market_change(&change);
                prediction.rewards.market_change_with_grids(grids, &change);
                match change {
                    Observed::Book { made, .. } => record(made),
                    Observed::Print {
                        origin,
                        listing,
                        print,
                        made,
                    } => {
                        record(made);
                        prediction.fills.start_flow(made.monotonic_ns);
                        prediction.fills.print(
                            &origin,
                            scoped_key(listing.id()),
                            print.side,
                            &print.price,
                            &print.quantity,
                        );
                    }
                    Observed::Series(tick) => {
                        record(tick.made);
                        if !self.dirty_series_full {
                            if let Ok(label) = std::str::from_utf8(&tick.name.label) {
                                self.dirty_series_ticks.insert((
                                    tick.name.party.clone(),
                                    tick.name.quantity.clone(),
                                    label.to_owned(),
                                ));
                            }
                        }
                    }
                    Observed::Origin { made, .. }
                    | Observed::Ended { made, .. }
                    | Observed::Lifecycle { made, .. } => record(made),
                    Observed::Discontinuity { run, from, to } => {
                        if from < to {
                            self.gaps.push((run, from, to));
                        }
                    }
                }
            },
        )?;
        if self.source.run() != self.run {
            return Err("market run differs from exact follower".into());
        }
        self.latest = latest;
        self.last_ns = last_ns;
        let end = self.source.position();
        let runs = overlaid.runs;
        if overlaid.reread {
            self.dirty_series_full = true;
            self.dirty_series_ticks.clear();
        }
        let changed = overlaid.reread || !runs.is_empty() || previous_gaps != self.gaps.len();
        if changed {
            for witness in &overlaid.reads {
                self.last_ns = self.last_ns.max(witness.monotonic_ns);
            }
            let (reads, read_digest) = commit_reads(&overlaid.reads);
            prediction.market(self.run, end)?;
            self.schedule.push(Arc::new(Drain {
                cut,
                end,
                runs,
                reads,
                read_digest,
                change_digest: overlaid.change_digest.map(|digest| hex(&digest)),
                depth_pages: overlaid.depth_pages,
            }));
        }
        Ok((changed, overlaid.reread, overlaid.has_more))
    }

    pub(super) fn drain(
        &mut self,
        follower: &mut Follower,
        tally: &mut Tally,
    ) -> Result<bool, String> {
        let previous_gaps = self.gaps.len();
        let (view, market) = follower.market_parts();
        let mut latest = self.latest;
        let mut last_ns = self.last_ns;
        let mut record = |made: Made| {
            latest = latest.max(Some(made.receipt));
            last_ns = last_ns.max(made.monotonic_ns);
        };
        let overlaid =
            tally.prediction.obs.overlay(
                market,
                &mut self.source,
                |change| {
                    tally.prediction.fills.market_change(&change);
                    tally.prediction.rewards.market_change(view, &change);
                    match change {
                        Observed::Book { made, .. } => record(made),
                        Observed::Print {
                            origin,
                            listing,
                            print,
                            made,
                        } => {
                            record(made);
                            tally.prediction.fills.start_flow(made.monotonic_ns);
                            tally.prediction
                                .fills
                                .print(&origin, scoped_key(listing.id()), print.side, &print.price, &print.quantity);
                        }
                        Observed::Series(tick) => {
                        record(tick.made);
                        if !self.dirty_series_full {
                            if let Ok(label) = std::str::from_utf8(&tick.name.label) {
                                self.dirty_series_ticks.insert((
                                    tick.name.party.clone(),
                                    tick.name.quantity.clone(),
                                    label.to_owned(),
                                ));
                            }
                        }
                    }
                        Observed::Origin { made, .. }
                        | Observed::Ended { made, .. }
                        | Observed::Lifecycle { made, .. } => record(made),
                        Observed::Discontinuity { run, from, to } => {
                            if from < to {
                                self.gaps.push((run, from, to));
                            }
                        }
                    }
                },
            )?;
        if self.source.run() != self.run {
            return Err("market run differs from exact follower".into());
        }
        self.latest = latest;
        self.last_ns = last_ns;
        let end = self.source.position();
        if overlaid.reread {
            tally.reread_market = true;
        }
        // The writer can lap the reader while books are scored. The
        // publication boundaries belong to the same read as the prices.
        let runs = overlaid.runs;
        let changed = overlaid.reread || !runs.is_empty() || previous_gaps != self.gaps.len();
        if changed {
            for witness in &overlaid.reads {
                self.last_ns = self.last_ns.max(witness.monotonic_ns);
            }
            let (reads, read_digest) = commit_reads(&overlaid.reads);
            tally.prediction.market(self.run, end)?;
            self.schedule.push(Arc::new(Drain {
                cut: follower.view().cut_u64(),
                end,
                runs,
                reads,
                read_digest,
                change_digest: overlaid.change_digest.map(|digest| hex(&digest)),
                depth_pages: overlaid.depth_pages,
            }));
        }
        Ok(changed)
    }

    pub(super) fn seal_read(
        &mut self,
        sealed_cut: u64,
        obs_digest: &[u8; 32],
        wall_ns: u64,
        monotonic_ns: u64,
        live_cells: Option<LiveCellsRead>,
    ) -> Result<Read, String> {
        if self.last_ns > monotonic_ns
            || live_cells.as_ref().is_some_and(|live| live.last_ns > monotonic_ns)
        {
            return Err("market evidence is in the future".into());
        }
        let end = self.source.position();
        self.pending = Some((sealed_cut, end, self.schedule.len(), self.gaps.len()));
        Ok(Read {
            schedule: self.schedule.clone(),
            run: self.run,
            begin: self.begin,
            end,
            wall_ns,
            monotonic_ns,
            observations: hex(obs_digest),
            last_receipt: self.latest,
            gaps: self.gaps.clone(),
            live_cells,
        })
    }

    #[cfg(test)]
    pub(super) fn read_drained(
        &mut self,
        tally: &Tally,
        clock: tape::clock::Stamp,
    ) -> Result<Read, String> {
        if self.last_ns > clock.monotonic_ns {
            return Err("market evidence is in the future".into());
        }
        Ok(self.finish(tally, clock.wall_ns, clock.monotonic_ns))
    }

    fn finish(&mut self, tally: &Tally, wall_ns: u64, monotonic_ns: u64) -> Read {
        let end = self.source.position();
        self.pending = Some((tally.cut, end, self.schedule.len(), self.gaps.len()));
        Read {
            schedule: self.schedule.clone(),
            run: self.run,
            begin: self.begin,
            end,
            wall_ns,
            monotonic_ns,
            observations: hex(&tally.prediction.obs.digest()),
            last_receipt: self.latest,
            gaps: self.gaps.clone(),
            live_cells: None,
        }
    }

    // Only a durable decision advances the evidence boundary. A failed
    // valuation or submission leaves its drains for the next snapshot.
    // Drains arriving during the solve belong to the next decision too.
    pub(super) fn recorded(&mut self) -> Result<(), String> {
        let (_, end, drains, gaps) = self
            .pending
            .take()
            .ok_or("recorded decision without a market read")?;
        self.begin = end;
        self.schedule.drain(..drains);
        self.gaps.drain(..gaps);
        Ok(())
    }

    /// Idempotent multi-island acknowledgement: multiple independent islands sealed from the
    /// same cut (or out-of-order across overlapping cuts) advance the market drain boundary
    /// once when `ack_cut >= pending_cut` without crashing sibling islands.
    pub(super) fn recorded_cut(&mut self, ack_cut: u64) -> Result<(), String> {
        let should_advance = match self.pending {
            Some((pending_cut, _, _, _)) => ack_cut >= pending_cut,
            None => false,
        };
        if !should_advance {
            return Ok(());
        }
        if let Some((_, end, drains, gaps)) = self.pending.take() {
            self.begin = end;
            self.schedule.drain(..drains);
            self.gaps.drain(..gaps);
        }
        Ok(())
    }

    /// Clear an unrecorded pending boundary when `folding.freeze` produces no publishable cut
    /// (`Ok(None)` / `Err`) after `capture_boundary` already unpaused the empirical worker.
    pub(super) fn discard_pending(&mut self) {
        self.pending = None;
    }

    #[cfg(test)]
    pub(super) fn verify(&mut self, tally: &Tally, cited: &Read, slots: &mut ReplaySlots) -> Result<(), String> {
        self.verify_with_live(tally, cited, slots, None)
    }

    pub(super) fn verify_with_live(
        &mut self,
        tally: &Tally,
        cited: &Read,
        slots: &mut ReplaySlots,
        verified_live: Option<LiveCellsRead>,
    ) -> Result<(), String> {
        if self.last_ns > cited.monotonic_ns
            || verified_live.as_ref().is_some_and(|live| live.last_ns > cited.monotonic_ns)
        {
            return Err("market evidence is in the future".into());
        }
        let mut actual = self.finish(tally, cited.wall_ns, cited.monotonic_ns);
        actual.live_cells = verified_live;
        slots.align(&mut actual.schedule, &cited.schedule)?;
        if actual != *cited {
            return Err(format!(
                "market publications differ at {}, cited {}",
                actual.end, cited.end
            ));
        }
        self.recorded()
    }
}

#[cfg(test)]
#[path = "market/recorded.rs"]
mod recorded;

#[cfg(test)]
mod multi_island_tests {
    use super::*;
    use tape::shm::changes::ChangesWriter;

    #[test]
    fn recorded_cut_deduplicates_sibling_islands_and_handles_out_of_order_cuts() {
        let dir = std::env::temp_dir().join(format!("semarb-market-recorded-cut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("tmp dir");
        let ring = dir.join("market.ring");
        let _cells = tape::shm::cells::Cells::create(&ring.with_extension("cells"), 77).expect("cells");
        let _writer = ChangesWriter::create(&ring.with_extension("changes"), 64, 77).expect("changes");
        let mut feed = Feed::live(&ring, 77, 0).expect("live feed");

        // Cut 100 seals once, then 3 sibling islands (PMUS, Kalshi, Coinbase) ack cut 100.
        feed.pending = Some((100, 10, 0, 0));
        feed.recorded_cut(100).expect("island 1 acks cut 100");
        assert_eq!(feed.begin, 10);
        assert!(feed.pending.is_none());
        feed.recorded_cut(100).expect("island 2 same-cut ack must not crash");
        feed.recorded_cut(100).expect("island 3 same-cut ack must not crash");
        assert_eq!(feed.begin, 10);

        // Cut 105 seals while a slower island from cut 100 is still finishing.
        feed.pending = Some((105, 25, 0, 0));
        feed.recorded_cut(100).expect("stale island from cut 100 must not consume cut 105 pending");
        assert_eq!(feed.begin, 10, "begin must stay at 10 until cut >= 105 acks");
        assert!(feed.pending.is_some());
        feed.recorded_cut(105).expect("island from cut 105 advances begin cleanly");
        assert_eq!(feed.begin, 25);
        assert!(feed.pending.is_none());

        let _ = std::fs::remove_dir_all(dir);
    }
}
