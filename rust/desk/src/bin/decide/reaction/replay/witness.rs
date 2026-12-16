//! The order of socket publications is independent of the order in
//! which the reader copied slots. Decode in publication order, pin each
//! cited cell while it is current, and deliver only the recorded prefix.
use super::{market, BTreeMap, BTreeSet, Change, Publication, Split, VecDeque};
use tape::shm::cells::CellRead;

type Key = (u64, u64);

#[derive(Default)]
pub(super) struct Witnesses {
    order: VecDeque<market::Run>,
    positions: BTreeMap<Key, usize>,
    staged: VecDeque<Publication>,
    next: usize,
    wanted: BTreeMap<Key, usize>,
    held: BTreeMap<Key, BTreeMap<u32, CellRead>>,
    local: BTreeMap<u32, u32>,
    recorded: BTreeMap<u32, u32>,
}

impl Witnesses {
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
        self.local.clear();
        self.recorded.clear();
        self.held.clear();
        Ok(())
    }

    pub(super) fn pin(&mut self, slot: u32, image: &CellRead) {
        let key = (image.receipt, image.stream_id);
        if self.wanted.contains_key(&key) {
            self.held.entry(key).or_default().insert(slot, image.clone());
        }
    }

    fn images(&mut self, reads: &[market::Coordinate], mut changed: BTreeSet<u32>) -> Result<Vec<(u32, CellRead)>, String> {
        let mut groups = BTreeMap::<Key, Vec<u32>>::new();
        let mut last = None;
        for &market::Coordinate(slot, receipt, stream) in reads {
            if last.is_some_and(|prior| prior >= slot) {
                return Err("unordered or repeated market read".into());
            }
            last = Some(slot);
            groups.entry((receipt, stream)).or_default().push(slot);
            if let Some(local) = self.local.get(&slot) {
                changed.remove(local);
            }
        }
        // A snapshot can publish many books at one receipt. Resolve
        // singletons and later revisions before their shared snapshot.
        let mut groups: Vec<_> = groups.into_iter().collect();
        groups.sort_unstable_by_key(|(key, _)| self.held.get(key).map(BTreeMap::len));
        for (key, slots) in groups {
            let images = self.held.get(&key).ok_or_else(|| format!("no cell for {key:?}"))?;
            let mut candidates = images.keys().copied().filter(|slot| changed.contains(slot));
            let mut added = Vec::new();
            for recorded in slots {
                if self.local.contains_key(&recorded) {
                    continue;
                }
                let local = candidates.next().ok_or_else(|| format!("no slot for {recorded} at {key:?} images={} remaining={}",images.len(),changed.len()))?;
                if self.recorded.insert(local, recorded).is_some() {
                    return Err(format!("changed replay identity {local} at {key:?}"));
                }
                self.local.insert(recorded, local);
                added.push(local);
            }
            for local in added {
                changed.remove(&local);
            }
        }
        if !changed.is_empty() {
            return Err(format!("{} unmatched market slots", changed.len()));
        }
        let mut result = Vec::with_capacity(reads.len());
        for &market::Coordinate(slot, receipt, stream) in reads {
            let key = (receipt, stream);
            let local = self.local[&slot];
            let image = self.held[&key].get(&local)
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
        // A stable read can also precede the very last published run.
        for &market::Coordinate(_, receipt, stream) in &drain.reads {
            if !self.witness.positions.contains_key(&(receipt, stream)) {
                self.release(receipt, stream)?;
            }
        }
        let mut changed = BTreeSet::new();
        for run in &drain.runs {
            let (made, changes, mut images) = self.witness.staged.pop_front().ok_or("missing staged publication")?;
            if (made.receipt, made.stream_id) != (run.0, run.1) {
                return Err("reordered replay run".into());
            }
            for change in &changes {
                if let Change::Book { slot, .. } = change {
                    changed.insert(*slot);
                } else if let Change::Ended { slot } = change {
                    if self.overlay.feed.source.position() != 0 { changed.remove(slot); }
                }
            }
            self.overlay.ordered.publish_images(made, &changes, &mut images).map_err(|e| e.to_string())?;
        }
        let images = self.witness.images(&drain.reads, changed)?;
        self.overlay.feed.source.replay_books(images).map_err(|e| e.to_string())
    }
}
