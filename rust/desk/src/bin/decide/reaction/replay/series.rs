//! Different sockets may update a series before reserving a whole
//! publication. At a disagreement between receipt and publication order,
//! only the writer's authenticated revision identifies the actual ordering.
use super::{BTreeMap, BTreeSet, Change, Publication};
use std::path::Path;
use tape::shm::changes::{Journal, Ordered};

#[derive(Default)]
pub(super) struct Bindings {
    local: BTreeMap<u32, u32>,
    recorded: BTreeMap<u32, u32>,
}

impl Bindings {
    pub(super) fn reconcile(
        &mut self, tape: &Path, run: u64, mut at: u64, runs: &mut [Publication],
    ) -> Result<(), String> {
        let mut latest = BTreeMap::new();
        let mut crossed = BTreeSet::new();
        for (_, changes, _) in runs.iter() {
            for &change in changes {
                if let Change::Series { slot, cell_seq, .. } = change {
                    if latest.insert(slot, cell_seq).is_some_and(|prior| prior >= cell_seq) {
                        crossed.insert(slot);
                    }
                }
            }
        }
        if crossed.is_empty() {
            return Ok(());
        }
        let mut journal = Journal::at(tape, run);
        let mut batch = Ordered::default();
        let mut remaining = BTreeSet::new();
        let mut used = BTreeSet::new();
        for (made, changes, payloads) in runs {
            let mut loaded = false;
            let mut values = payloads.values.iter();
            for (i, change) in changes.iter_mut().enumerate() {
                let value_bytes = if change.has_value() { values.next() } else { None };
                let Change::Series { slot, cell_seq, value } = change else { continue };
                if !crossed.contains(slot) {
                    continue;
                }
                if !loaded {
                    journal.recorded(at, &mut batch)
                        .map_err(|e| format!("market series evidence at {at}: {e}"))?;
                    loaded = true;
                }
                let entry = batch.entries.get(i).ok_or("short series publication")?;
                let Change::Series { slot: recorded, cell_seq: observed, value: original } = entry.change else {
                    return Err("archived series kind differs".into());
                };
                if entry.made != *made || original != *value || observed == 0 || observed & 1 != 0
                    || *self.local.entry(*slot).or_insert(recorded) != recorded
                    || *self.recorded.entry(recorded).or_insert(*slot) != *slot
                {
                    return Err(format!("archived series identity or payload differs at {at}"));
                }
                if let Some(bytes) = value_bytes {
                    let offset = batch.entries[..i].iter().filter(|e| e.change.has_value()).count();
                    if batch.values().get(offset) != Some(bytes) {
                        return Err(format!("archived series value differs at {at}"));
                    }
                }
                if !remaining.insert((*slot, *cell_seq)) || !used.insert((*slot, observed)) {
                    return Err(format!("duplicate series revision at {at}"));
                }
                *cell_seq = observed;
            }
            if loaded && batch.entries.len() != changes.len() {
                return Err(format!("archived series publication width differs at {at}"));
            }
            at = at.checked_add(u64::try_from(changes.len()).map_err(|_| "publication width")?)
                .ok_or("series publication position overflow")?;
        }
        if remaining != used {
            return Err("archived series revisions differ from decoded writes".into());
        }
        Ok(())
    }
}
