//! The order of socket publications is independent of the order in
//! which the reader copied slots. Decode in publication order, pin each
//! cited cell while it is current, and deliver only the recorded prefix.
use super::{market, BTreeMap, BTreeSet, Change, Publication, Split, VecDeque};
use tape::shm::cells::{CellRead, CellsReader};

#[path = "series.rs"]
mod series;

type Key = (u64, u64);

#[derive(Default)]
pub(super) struct Witnesses {
    tape: std::path::PathBuf,
    series: series::Bindings,
    order: VecDeque<market::Run>,
    positions: BTreeMap<Key, usize>,
    staged: VecDeque<Publication>,
    next: usize,
    attached: bool,
    wanted: BTreeMap<Key, usize>,
    held: BTreeMap<Key, BTreeMap<u32, CellRead>>,
    local: BTreeMap<u32, u32>,
    recorded: BTreeMap<u32, u32>,
}

impl Witnesses {
    pub(super) fn new(tape: &std::path::Path) -> Self {
        Self { tape: tape.to_owned(), ..Self::default() }
    }

    pub(super) fn plan(&mut self, drain: &market::Drain) {
        for market::Coordinate(_, receipt, stream) in &drain.reads {
            *self.wanted.entry((*receipt, *stream)).or_default() += 1;
        }
        for run in &drain.runs {
            self.order.push_back(run.clone());
            self.positions.entry((run.0, run.1)).or_insert(self.order.len());
        }
    }

    pub(super) fn reset(&mut self) -> Result<(), String> {
        if !self.staged.is_empty() {
            return Err("undelivered market publication at writer boundary".into());
        }
        self.series = series::Bindings::default();
        self.attached = false;
        self.local.clear();
        self.recorded.clear();
        self.held.clear();
        Ok(())
    }

    pub(super) fn pin(
        &mut self, cells: &mut CellsReader, slot: u32, image: &CellRead,
    ) -> Result<(), String> {
        let key = (image.receipt, image.stream_id);
        if self.wanted.contains_key(&key) {
            // Endings can precede the descriptor itself. Preserve their
            // effect on this read, never on the raw publication image.
            let mut pinned = image.clone();
            cells.mask_book(slot, &mut pinned).map_err(|e| e.to_string())?;
            self.held.entry(key).or_default().insert(slot, pinned);
        }
        Ok(())
    }

    fn images(&mut self, reads: &[market::Coordinate], mut changed: BTreeSet<u32>) -> Result<Vec<(u32, CellRead)>, String> {
        let mut groups = BTreeMap::<Key, Vec<u32>>::new();
        let mut last = None;
        for &market::Coordinate(slot, receipt, stream) in reads {
            if last.is_some_and(|prior| prior >= slot) {
                return Err("unordered or repeated market read".into());
            }
            last = Some(slot);
            if let Some(local) = self.local.get(&slot) {
                if !changed.remove(local) {
                    return Err(format!("read of unchanged book {slot}"));
                }
            } else {
                groups.entry((receipt, stream)).or_default().push(slot);
            }
        }
        // A replacement socket can publish nearly all books from a
        // previous snapshot at one receipt. A book appears in several
        // snapshots but is read from only one. Eliminate fully determined
        // groups before binding the remaining books of an older socket.
        while !groups.is_empty() {
            let prior = groups.len();
            let mut later = BTreeMap::new();
            for (key, slots) in groups {
                let images = self.held.get(&key).ok_or_else(|| format!("no cell for {key:?}"))?;
                let candidates: Vec<_> = images.keys().copied()
                    .filter(|slot| changed.contains(slot)).collect();
                if candidates.len() < slots.len() {
                    return Err(format!("{} candidates for {} at {key:?}", candidates.len(), slots.len()));
                }
                if candidates.len() != slots.len() {
                    later.insert(key, slots);
                    continue;
                }
                for (recorded, local) in slots.into_iter().zip(candidates) {
                    if self.recorded.insert(local, recorded).is_some() {
                        return Err(format!("changed replay identity {local} at {key:?}"));
                    }
                    self.local.insert(recorded, local);
                    changed.remove(&local);
                }
            }
            if prior == later.len() {
                // A socket revises several books together. The copy can
                // straddle a later revision of that same group. Bind the
                // union by descriptor order, then select each revision.
                let mut rosters = BTreeMap::<Vec<u32>, Vec<Key>>::new();
                for &key in later.keys() {
                    let roster = self.held[&key].keys().copied()
                        .filter(|slot| changed.contains(slot)).collect();
                    rosters.entry(roster).or_default().push(key);
                }
                for (roster, keys) in rosters {
                    let mut slots: Vec<_> = keys.iter().flat_map(|key| &later[key]).copied().collect();
                    if slots.len() != roster.len() {
                        continue;
                    }
                    slots.sort_unstable();
                    for (recorded, local) in slots.into_iter().zip(roster) {
                        if !changed.remove(&local) || self.recorded.insert(local, recorded).is_some() {
                            return Err("inconsistent replay book roster".into());
                        }
                        self.local.insert(recorded, local);
                    }
                    for key in keys {
                        later.remove(&key);
                    }
                }
                if prior == later.len() {
                    return Err(format!("ambiguous replay ownership for {} slots", changed.len()));
                }
            }
            groups = later;
        }
        if !changed.is_empty() {
            return Err(format!("{} unmatched market slots", changed.len()));
        }
        let mut result = Vec::with_capacity(reads.len());
        for &market::Coordinate(slot, receipt, stream) in reads {
            let key = (receipt, stream);
            let local = self.local[&slot];
            let image = self.held.get(&key).and_then(|images| images.get(&local))
                .ok_or_else(|| format!("no revision for {slot}/{local} at {key:?}"))?;
            result.push((local, image.clone()));
            let remaining = self.wanted.get_mut(&key).ok_or("unplanned market read")?;
            *remaining -= 1;
            if *remaining == 0 {
                self.wanted.remove(&key);
                self.held.remove(&key);
            }
        }
        Ok(result)
    }
}

impl Split {
    pub(super) fn replay_drain(&mut self, drain: &market::Drain) -> Result<(), String> {
        let through = self.witness.next - self.witness.staged.len() + drain.runs.len();
        let mut stage = through;
        for &market::Coordinate(_, receipt, stream) in &drain.reads {
            if let Some(index) = self.witness.positions.get(&(receipt, stream)) {
                stage = stage.max(*index);
            }
        }
        while self.witness.next < stage {
            let run = self.witness.order.pop_front().ok_or("missing planned publication")?;
            let publication = self.regenerate(run)?;
            self.witness.staged.push_back(publication);
            self.witness.next += 1;
        }
        // Beyond the last cited publication, release socket frames
        // in tape order. Newer observations on a replacement socket
        // must not suppress a read from its earlier predecessor.
        let mut tail = BTreeSet::new();
        for &market::Coordinate(_, receipt, stream) in &drain.reads {
            if !self.witness.positions.contains_key(&(receipt, stream)) {
                tail.insert((receipt, stream));
            }
        }
        for (receipt, stream) in tail {
            self.release(receipt, stream)?;
        }
        self.witness.series.reconcile(
            &self.witness.tape,
            self.overlay.feed.source.run(),
            self.overlay.feed.source.position(),
            self.witness.staged.make_contiguous().get_mut(..drain.runs.len()).ok_or("missing replay runs")?,
        )?;
        let mut changed = BTreeSet::new();
        for run in &drain.runs {
            let (made, changes, images) = self.witness.staged.pop_front().ok_or("missing staged publication")?;
            if (made.receipt, made.stream_id) != (run.0, run.1) {
                return Err("reordered replay run".into());
            }
            for change in &changes {
                if let Change::Book { slot, .. } = change {
                    changed.insert(*slot);
                } else if let Change::Ended { slot } = change {
                    // The initial full read also observes withdrawn books.
                    if self.witness.attached {
                        changed.remove(slot);
                    }
                }
            }
            images.publish(&self.overlay.ordered, made, &changes)?;
        }
        let mut images = self.witness.images(&drain.reads, changed)?;
        // An existing pin may outlive its listing. Observe visibility
        // at the cited copy without ever rereading the ladder.
        for (slot, image) in &mut images {
            self.overlay.feed.source.cells().mask_book(*slot, image).map_err(|e| e.to_string())?;
        }
        self.overlay.feed.source.replay_books(images).map_err(|e| e.to_string())?;
        self.witness.attached = true;
        Ok(())
    }
}
