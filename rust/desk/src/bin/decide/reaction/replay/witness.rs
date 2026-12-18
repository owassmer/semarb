//! The order of socket publications is independent of the order in
//! which the reader copied slots. Decode in publication order, pin each
//! cited cell while it is current, and deliver only the recorded prefix.
use super::{market, BTreeMap, BTreeSet, Change, Publication, Split, VecDeque};
use tape::shm::{
    cells::{CellRead, CellsReader, SeriesValue},
    changes::{Made, Value as ChangeValue},
};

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
    wanted_series: BTreeMap<Key, usize>,
    held_series: BTreeMap<Key, BTreeMap<u32, SeriesValue>>,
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

    pub(super) fn plan_live(&mut self, live: &market::LiveCellsRead) {
        for entry in &live.entries {
            let key = (entry.receipt, entry.stream_id);
            if entry.is_series {
                *self.wanted_series.entry(key).or_default() += 1;
            } else {
                *self.wanted.entry(key).or_default() += 1;
            }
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
        self.held_series.clear();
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

    pub(super) fn pin_series(
        &mut self,
        slot: u32,
        cell_seq: u64,
        value: ChangeValue,
        made: Made,
    ) {
        let key = (made.receipt, made.stream_id);
        if self.wanted_series.contains_key(&key) {
            let pinned = SeriesValue {
                seq: cell_seq,
                value: value.units,
                scale: value.scale,
                flags: value.flags,
                valid_ns: value.valid_ns,
                receipt: made.receipt,
                wall_ns: made.wall_ns,
                monotonic_ns: made.monotonic_ns,
                stream_id: made.stream_id,
            };
            self.held_series.entry(key).or_default().insert(slot, pinned);
        }
    }

    pub(super) fn take_live_book(&mut self, key: Key, local_slot: u32) -> Result<CellRead, String> {
        let image = self
            .held
            .get(&key)
            .and_then(|images| images.get(&local_slot))
            .cloned()
            .ok_or_else(|| format!("missing live replay book for slot {local_slot} at {key:?}"))?;
        let remaining = self.wanted.get_mut(&key).ok_or("unplanned live book read")?;
        *remaining -= 1;
        if *remaining == 0 {
            self.wanted.remove(&key);
            self.held.remove(&key);
        }
        Ok(image)
    }

    pub(super) fn take_live_series(
        &mut self,
        key: Key,
        local_slot: u32,
    ) -> Result<SeriesValue, String> {
        let value = self
            .held_series
            .get(&key)
            .and_then(|values| values.get(&local_slot))
            .cloned()
            .ok_or_else(|| format!("missing live replay series for slot {local_slot} at {key:?}"))?;
        let remaining = self
            .wanted_series
            .get_mut(&key)
            .ok_or("unplanned live series read")?;
        *remaining -= 1;
        if *remaining == 0 {
            self.wanted_series.remove(&key);
            self.held_series.remove(&key);
        }
        Ok(value)
    }

    // A copy can straddle two unequal snapshots of the same instruments.
    // Where their intersections do not determine ownership, only the
    // authenticated publication tells us the writer's physical slots.
    // Use it to name regenerated books, never to supply missing depth.
    fn bind_recorded(
        &mut self, run: u64, mut at: u64, count: usize, changed: &mut BTreeSet<u32>,
        groups: &BTreeMap<Key, Vec<u32>>,
    ) -> Result<(), String> {
        use tape::shm::changes::{Journal, Ordered};
        let mut required: BTreeMap<_, _> = groups.iter()
            .flat_map(|(key, slots)| slots.iter().map(move |slot| (*slot, *key))).collect();
        let mut journal = Journal::at(&self.tape, run);
        let mut batch = Ordered::default();
        for (made, changes, images) in self.staged.iter().take(count) {
            if required.is_empty() {
                break;
            }
            if changes.iter().any(|c| matches!(c, Change::Book { slot, .. } if changed.contains(slot))) {
                journal.recorded(at, &mut batch)
                    .map_err(|e| format!("market book evidence at {at}: {e}"))?;
                if batch.entries.len() != changes.len() || batch.books() != images.books {
                    return Err(format!("archived book publication differs at {at}"));
                }
                for (change, entry) in changes.iter().zip(&batch.entries) {
                    let Change::Book { slot, cell_seq, top } = *change else { continue };
                    let Change::Book { slot: recorded, cell_seq: seq, top: original } = entry.change else {
                        return Err(format!("archived book kind differs at {at}"));
                    };
                    if entry.made != *made || seq != cell_seq || original != top
                        || self.local.get(&recorded).is_some_and(|other| *other != slot)
                        || self.recorded.get(&slot).is_some_and(|other| *other != recorded)
                    {
                        return Err(format!("archived book identity or revision differs at {at}"));
                    }
                    if let Some(key) = required.remove(&recorded) {
                        if !changed.remove(&slot) || !self.held[&key].contains_key(&slot) {
                            return Err(format!("uncited archived book at {at}"));
                        }
                        self.local.insert(recorded, slot);
                        self.recorded.insert(slot, recorded);
                    }
                }
            }
            at = at.checked_add(u64::try_from(changes.len()).map_err(|_| "publication width")?)
                .ok_or("book publication position overflow")?;
        }
        if !required.is_empty() {
            return Err(format!("ambiguous replay ownership for {} slots", required.len()));
        }
        Ok(())
    }

    fn images(
        &mut self, drain: &market::Drain, mut changed: BTreeSet<u32>, run: u64, at: u64,
    ) -> Result<Vec<(u32, CellRead)>, String> {
        let reads = &drain.reads;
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
        // The initial named scan can see a first write before the writer
        // publishes it. Several cited frames can cover overlapping parts
        // of that scan. Only published slots are mandatory, so distinguish
        // them from the possible additional pins until ownership is known.
        let mut optional = BTreeSet::new();
        if !self.attached && changed.len() < reads.len() {
            for key in groups.keys() {
                if let Some(images) = self.held.get(key) {
                    for &slot in images.keys() {
                        if changed.insert(slot) {
                            optional.insert(slot);
                        }
                    }
                }
            }
        }
        // A replacement socket can publish nearly all books from a
        // previous snapshot at one receipt. A book appears in several
        // snapshots but is read from only one. Eliminate fully determined
        // groups before binding the remaining books of an older socket.
        while !groups.is_empty() {
            if !optional.is_empty() {
                let needed: usize = groups.values().map(Vec::len).sum();
                if changed.difference(&optional).count() >= needed {
                    changed.retain(|slot| !optional.contains(slot));
                    optional.clear();
                }
            }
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
                    // Only the initial scan can cite slots with no delivered
                    // publication. Resolve their identities from the same
                    // writer's planned runs staged for those reads. Leave the
                    // actual delivery cursor and uncited tail untouched.
                    let available = if optional.is_empty() { drain.runs.len() } else { self.staged.len() };
                    self.bind_recorded(run, at, available, &mut changed, &later)?;
                    break;
                }
            }
            groups = later;
        }
        let missing = changed.difference(&optional).count();
        if missing != 0 {
            return Err(format!("{missing} unmatched market slots"));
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
        for (run, (made, changes, _)) in drain.runs.iter().zip(&self.witness.staged) {
            if (made.receipt, made.stream_id) != (run.0, run.1) {
                return Err("reordered replay run".into());
            }
            for change in changes {
                if let Change::Book { slot, .. } = change {
                    changed.insert(*slot);
                } else if let Change::Ended { slot } = change {
                    // The initial full read also observes withdrawn books.
                    if self.witness.attached {
                        changed.remove(slot);
                    }
                }
            }
        }
        let source = &self.overlay.feed.source;
        let mut images = self.witness.images(drain, changed, source.run(), source.position())?;
        for (made, changes, payloads) in self.witness.staged.drain(..drain.runs.len()) {
            payloads.publish(&self.overlay.ordered, made, &changes)?;
        }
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
