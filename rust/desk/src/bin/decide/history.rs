//! A replica and its economic history must cross a transport gap together.
//! The publisher checkpoint alone omits pending trials and the catalog cursor.
use super::{Intake, Replica, Tally, TapeReader};
use intake::{
    bus::{Applied, Published, Publisher},
    ops::{self, LedgerReader, Steps},
};
use std::{
    io,
    path::{Path, PathBuf},
};
use tape::record::Seq;

/// The full fold writes its own store. A decision-only build may also read a
/// different snapshot format if the step streams still have the same roots.
fn stores(tape: &Path) -> io::Result<Vec<PathBuf>> {
    let own = ops::store_dir(tape, &ops::identity());
    let streams = ops::stream_forms();
    let mut compatible = Vec::new();
    for (dir, forms) in ops::stores(tape)? {
        if forms.is_some_and(|f| streams.reads_roots(&f).is_ok()) {
            compatible.push(dir);
        }
    }
    compatible.sort_by_key(|dir| dir != &own);
    Ok(compatible)
}

/// Acquire the new anchors before the caller drops the preceding set.
/// An advancing ring can require several consecutive repairs before it
/// delivers a single joined step.
pub(super) fn hold(tape: &Path, next: u64) -> io::Result<Vec<ops::ReadAnchor>> {
    let mut anchors = Vec::new();
    for dir in stores(tape)? {
        if let Some(anchor) = ops::ReadAnchor::hold(&dir, next)? {
            anchors.push(anchor);
        }
    }
    Ok(anchors)
}

type Deliver<'a> = dyn FnMut(&mut Tally, [u8; 32]) -> Result<(), String> + 'a;

struct History<'a> {
    tape: &'a Path,
    replica: Replica,
    tally: &'a mut Tally,
    chain: &'a mut [u8; 32],
    deliver: &'a mut Deliver<'a>,
}

impl History<'_> {
    fn apply(&mut self, row: &Published) -> Result<(), String> {
        let mut applied = Applied {
            receipt: row.step.receipt.clone(),
            outcome: self
                .replica
                .apply(&row.step)
                .map_err(|e| format!("replica diverged: {e:?}"))?,
            chain: row.chain,
        };
        if self.tally.s1_deferred_mode {
            self.tally.step_published(&mut applied, self.replica.folded())?;
        } else {
            self.tally
                .step(&applied.receipt, self.replica.folded(), &applied.outcome)?;
        }
        *self.chain = row.chain;
        Ok(())
    }

    // Reconstruct decoder state from a real session boundary. Never apply
    // those receipts to the learner again. At the join, compare the full
    // prefix digest, including any steps with no visible economic effect.
    fn bridge_tape(&mut self, until: u64) -> Result<(), String> {
        let next = self.replica.next();
        let mut reader = TapeReader::open(self.tape).map_err(|e| format!("open tape: {e}"))?;
        let dir = ops::store_dir(self.tape, &ops::identity());
        let checkpoint = if next > 0 && dir.is_dir() {
            ops::resume_at(&dir, Some(reader.blob_store()), next - 1)
                .map_err(|e| format!("publisher checkpoint: {e:?}"))?
        } else {
            None
        };
        let mut publisher = if let Some(restored) = checkpoint {
            reader = TapeReader::open_at(self.tape, Seq(restored.cut + 1))
                .map_err(|e| format!("seek after checkpoint: {e}"))?;
            restored.publisher
        } else {
            Publisher::new(Intake::exact_with_blob_store(reader.blob_store()))
        };
        for cut in reader.next_seq().0..until {
            (self.deliver)(self.tally, *self.chain)?;
            if cut == next && publisher.chain() != *self.chain {
                return Err(format!("unlinked publisher before receipt {cut}"));
            }
            let env = reader
                .read_next()
                .map_err(|e| format!("read receipt {cut}: {e}"))?
                .ok_or_else(|| format!("tape ends before receipt {cut}, need {until}"))?;
            if env.seq.0 != cut {
                return Err(format!(
                    "missing receipt {cut}, tape resumes at {}",
                    env.seq.0
                ));
            }
            let row = publisher
                .take(&env)
                .map_err(|e| format!("publish {cut}: {e}"))?;
            if let Some(row) = row {
                if cut >= next {
                    self.apply(&row)?;
                }
            }
        }
        if publisher.chain() != *self.chain || publisher.taken() != until {
            return Err(format!("publisher and evidence differ at {until}"));
        }
        Ok(())
    }

    // Read up to a *linked* successor. A sparse publisher can omit receipts
    // on this plane. Leave a step at or beyond the ring boundary to the ring.
    fn drain(&mut self, steps: &mut Steps, target: u64) -> io::Result<bool> {
        while self.replica.next() < target {
            (self.deliver)(self.tally, *self.chain).map_err(io::Error::other)?;
            let Some(row) = steps.next_step()? else {
                if steps.at_visible_end() {
                    return Ok(false);
                }
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    match steps.ended() {
                        Some(why) => why.to_owned(),
                        None => "step reader stopped without an end".into(),
                    },
                ));
            };
            if row.step.cut() >= target {
                return Ok(true);
            }
            self.apply(&row).map_err(io::Error::other)?;
        }
        Ok(true)
    }

    fn advance(&mut self, target: u64) -> Result<(), String> {
        let mut reopened = None;
        while self.replica.next() < target {
            let next = self.replica.next();
            let mut bridge = target;
            let mut exhausted = false;
            for dir in stores(self.tape).map_err(|e| format!("step stores: {e}"))? {
                let through = match next {
                    0 => 0,
                    _ => next - 1,
                };
                let mut ledger = LedgerReader::open_from(&dir, through)
                    .map_err(|e| format!("ledger {}: {e}", dir.display()))?;
                let first = match ledger.next_entry() {
                    Ok(Some((entry, _))) => entry.step.cut(),
                    Ok(None) if ledger.at_visible_end() => {
                        exhausted = true;
                        continue;
                    }
                    Ok(None) => return Err(format!("ledger at {next}: {:?}", ledger.ended())),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                    Err(e) => return Err(format!("read ledger at {next}: {e}")),
                };
                // A pruned store may still be the best suffix. Replay up to
                // and including its first retained link, then verify that link.
                if first > through {
                    bridge = bridge.min(first.checked_add(1).ok_or("receipt overflow")?);
                    continue;
                }
                let gaps = ops::gaps(&dir).map_err(|e| format!("store gaps: {e}"))?;
                if let Some(gap) = gaps.iter().find(|g| g.after < next && next <= g.resumes) {
                    bridge = bridge.min(gap.resumes.checked_add(1).ok_or("receipt overflow")?);
                    continue;
                }
                let end = gaps
                    .iter()
                    .filter(|g| g.after >= next && g.after < target)
                    .map(|g| g.after + 1)
                    .fold(target, u64::min);
                let result = match Steps::open_from(&dir, next, *self.chain) {
                    Ok(mut steps) => self.drain(&mut steps, end),
                    Err(e) => {
                        // The ring may have run past even the last visible
                        // ledger record. Distinguish that from a wrong anchor.
                        let mut cursor = first;
                        while cursor < through {
                            let Some((entry, _)) =
                                ledger.next_entry().map_err(|err| err.to_string())?
                            else {
                                break;
                            };
                            cursor = entry.step.cut();
                        }
                        if cursor < through && ledger.at_visible_end() {
                            exhausted = true;
                            continue;
                        }
                        Err(e)
                    }
                };
                match result {
                    Ok(true) if end == target => return Ok(()),
                    Ok(true) => break,
                    Ok(false) => exhausted = true,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => exhausted = true,
                    Err(e)
                        if e.kind() == io::ErrorKind::InvalidData
                            && reopened != Some(self.replica.next()) =>
                    {
                        // Ledger and market streams rotate independently. Read
                        // a fresh pair before diagnosing a persistent bad link.
                        exhausted = true;
                    }
                    Err(e) => {
                        return Err(format!(
                            "store {} at {}: {e}",
                            dir.display(),
                            self.replica.next()
                        ))
                    }
                }
                if self.replica.next() != next {
                    break;
                }
            }
            if self.replica.next() != next {
                reopened = None;
                continue;
            }
            if exhausted && reopened != Some(next) {
                reopened = Some(next);
                continue;
            }
            self.bridge_tape(bridge)?;
            if bridge == target {
                return Ok(());
            }
            if self.replica.next() == next {
                return Err(format!("missing retained anchor after {next}"));
            }
            reopened = None;
        }
        Ok(())
    }
}

pub(super) fn advance_replica_forward(
    tape: &Path,
    replica: Replica,
    target: u64,
    tally: &mut Tally,
    chain: &mut [u8; 32],
    mut deliver: impl FnMut(&mut Tally, [u8; 32]) -> Result<(), String>,
) -> Result<Replica, String> {
    let start = replica.next();
    if tally.cut != start || target <= start || replica.chain() != Some(*chain) {
        return Err(format!(
            "gap cursor mismatch: evidence {}, replica {start}, target {target}",
            tally.cut
        ));
    }
    let mut history = History {
        tape,
        replica,
        tally,
        chain,
        deliver: &mut deliver,
    };
    history.advance(target)?;
    let next = history.replica.next();
    if next != history.tally.cut || next > target {
        return Err(format!("unpaired evidence after recovery at {next}"));
    }
    history.tally.gaps.push((start, next));
    let reader = TapeReader::open(tape).map_err(|e| format!("open governing bodies: {e}"))?;
    Ok(Replica::at(
        history.replica.into_folded(),
        Some(reader.blob_store()),
        next,
        *history.chain,
    ))
}
