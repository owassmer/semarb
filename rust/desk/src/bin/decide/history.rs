//! Repair a lapped decision reader without folding any account or listing twice.
//! Each side first follows its own linked step store. A recording supplies missing steps,
//! including the proof that a sparse suffix really is empty, from that plane's decoder state.
use super::{Intake, Replica, Tally, TapeReader};
use intake::{
    bus::{
        join::{Head, Rows},
        Published, Publisher,
    },
    ops::{self, LedgerReader, Steps},
    Plane,
};
use std::{
    io,
    path::{Path, PathBuf},
    sync::Arc,
};
use tape::record::Seq;

/// Lock both stores before releasing the previous set of anchors. In a sparse store the
/// last linked record can precede the latest decision, so retain that actual predecessor.
pub(super) fn hold(
    tape: &Path,
    replica: &intake::bus::join::Heads,
) -> io::Result<Vec<ops::ReadAnchor>> {
    let mut anchors = Vec::new();
    for (plane, head) in [
        (Plane::Catalog, replica.catalog),
        (Plane::Custody, replica.custody),
    ] {
        let dir = ops::plane_dir(tape, &ops::identity(), plane);
        if dir.is_dir() {
            if let Some(anchor) = ops::ReadAnchor::hold(&dir, head.next)? {
                anchors.push(anchor);
            }
        }
    }
    Ok(anchors)
}

type Tick<'a> = dyn FnMut() -> Result<(), String> + 'a;

enum Source {
    Store {
        steps: Box<Steps>,
        through: u64,
    },
    Tape {
        reader: Box<TapeReader>,
        publisher: Box<Publisher>,
        through: u64,
    },
}

struct Stream<'a> {
    tape: &'a Path,
    dir: PathBuf,
    plane: Plane,
    head: Head,
    source: Option<Source>,
    pending: Option<Published>,
    done: bool,
}

impl<'a> Stream<'a> {
    fn new(tape: &'a Path, plane: Plane, head: Head) -> Self {
        Self {
            tape,
            plane,
            head,
            dir: ops::plane_dir(tape, &ops::identity(), plane),
            source: None,
            pending: None,
            done: false,
        }
    }

    fn open(&mut self, target: u64, tick: &mut Tick<'_>) -> Result<Source, String> {
        if !self.dir.is_dir() {
            return self.bridge(target, tick);
        }
        let next = self.head.next;
        let gaps = ops::gaps(&self.dir).map_err(|e| format!("history gaps: {e}"))?;
        if let Some(gap) = gaps.iter().find(|g| g.after < next && next <= g.resumes) {
            return self.bridge((gap.resumes + 1).min(target), tick);
        }
        let through = gaps
            .iter()
            .filter(|g| g.after >= next)
            .map(|g| g.after + 1)
            .fold(target, u64::min);
        let prior = match next { 0 => 0, _ => next - 1 };
        let mut ledger = match LedgerReader::open_from(&self.dir, prior) {
            Ok(reader) => reader,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return self.bridge(target, tick),
            Err(e) => return Err(format!("open {:?} history: {e}", self.plane)),
        };
        // A recorded predecessor with a different chain is a conflict, not a retention gap.
        loop {
            let Some((entry, _)) = ledger.next_entry().map_err(|e| e.to_string())? else {
                if ledger.at_visible_end() {
                    return self.bridge(target, tick);
                }
                return Err(format!(
                    "broken {:?} ledger at {prior}: {:?}",
                    self.plane,
                    ledger.ended()
                ));
            };
            let cut = entry.step.cut();
            if cut < prior {
                tick()?;
                continue;
            }
            if cut > prior {
                return self.bridge((cut + 1).min(target), tick);
            }
            if next != 0 && entry.chain != self.head.chain {
                return Err(format!("foreign {:?} predecessor at {prior}", self.plane));
            }
            break;
        }
        let steps = Steps::open_from(&self.dir, next, self.head.chain)
            .map_err(|e| format!("link {:?} history at {next}: {e}", self.plane))?;
        Ok(Source::Store {
            steps: Box::new(steps),
            through,
        })
    }

    fn bridge(&self, through: u64, tick: &mut Tick<'_>) -> Result<Source, String> {
        let mut reader = TapeReader::open(self.tape).map_err(|e| format!("open tape: {e}"))?;
        let next = self.head.next;
        let checkpoint = if next > 0 && self.dir.is_dir() {
            ops::resume_at(&self.dir, Some(reader.blob_store()), next - 1)
                .map_err(|e| format!("history checkpoint: {e:?}"))?
        } else {
            None
        };
        let mut publisher = match checkpoint {
            Some(restored) => {
                reader = TapeReader::open_at(self.tape, Seq(restored.publisher.taken()))
                    .map_err(|e| format!("seek to decoder checkpoint: {e}"))?;
                restored.publisher
            }
            None => {
                let fold = match self.plane {
                    Plane::Custody => Intake::custody_with_blob_store(reader.blob_store()),
                    Plane::Catalog => Intake::exact_with_blob_store(reader.blob_store()),
                    Plane::Market => return Err("market data has its own cursor".into()),
                };
                Publisher::new(fold.for_plane(self.plane))
            }
        };
        if publisher.fold().plane() != Some(self.plane) || publisher.taken() > next {
            return Err("wrong plane or successor checkpoint".into());
        }
        while publisher.taken() < next {
            tick()?;
            Self::read(&mut reader, &mut publisher)?;
        }
        if publisher.chain() != self.head.chain {
            return Err(format!("unlinked {:?} archive at {next}", self.plane));
        }
        Ok(Source::Tape {
            reader: Box::new(reader),
            publisher: Box::new(publisher),
            through,
        })
    }

    fn read(
        reader: &mut TapeReader,
        publisher: &mut Publisher,
    ) -> Result<Option<Published>, String> {
        let next = publisher.taken();
        let env = reader
            .read_next()
            .map_err(|e| format!("read receipt {next}: {e}"))?
            .ok_or_else(|| format!("missing receipt {next}"))?;
        if env.seq.0 != next {
            return Err(format!(
                "history gap at {next}, tape resumes at {}",
                env.seq.0
            ));
        }
        Ok(publisher
            .take(&env)
            .map_err(|e| e.to_string())?
            .map(Arc::unwrap_or_clone))
    }

    fn peek(&mut self, target: u64, tick: &mut Tick<'_>) -> Result<Option<u64>, String> {
        while self.pending.is_none() && !self.done {
            if self.head.next >= target {
                self.done = true;
                break;
            }
            tick()?;
            if self.source.is_none() {
                self.source = Some(self.open(target, tick)?);
            }
            let row = match self.source.as_mut().ok_or("history source missing")? {
                Source::Store { steps, through } => {
                    if self.head.next >= *through {
                        self.source = None;
                        continue;
                    }
                    match steps.next_step().map_err(|e| e.to_string())? {
                        Some(row) => row,
                        None if steps.at_visible_end() => {
                            self.source = Some(self.bridge(target, tick)?);
                            continue;
                        }
                        None => {
                            return Err(format!(
                                "broken {:?} steps: {:?}",
                                self.plane,
                                steps.ended()
                            ))
                        }
                    }
                }
                Source::Tape {
                    reader,
                    publisher,
                    through,
                } => {
                    if publisher.taken() >= *through {
                        if *through == target {
                            self.done = true;
                        } else if self.head.next != *through {
                            return Err(format!(
                                "no {:?} step at recorded history anchor {through}",
                                self.plane
                            ));
                        }
                        self.source = None;
                        continue;
                    }
                    let Some(row) = Self::read(reader, publisher)? else {
                        continue;
                    };
                    row
                }
            };
            if row.step.cut() >= target {
                self.done = true;
            } else {
                self.head = Head {
                    next: row.step.cut() + 1,
                    chain: row.chain,
                };
                self.pending = Some(row);
            }
        }
        Ok(self.pending.as_ref().map(|row| row.step.cut()))
    }
}

pub(super) fn advance_replica_forward(
    tape: &Path,
    mut replica: Replica,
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
    let heads = replica.heads();
    let mut catalog = Stream::new(tape, Plane::Catalog, heads.catalog);
    let mut custody = Stream::new(tape, Plane::Custody, heads.custody);
    loop {
        let mut tick = || deliver(tally, *chain);
        let a = catalog.peek(target, &mut tick)?;
        let b = custody.peek(target, &mut tick)?;
        let Some(at) = a.into_iter().chain(b).min() else {
            break;
        };
        let rows = Rows {
            catalog: catalog.pending.take_if(|row| row.step.cut() == at),
            custody: custody.pending.take_if(|row| row.step.cut() == at),
        };
        if at < start {
            return Err(format!(
                "unseen step at {at} before decision prefix {start}"
            ));
        }
        let applied = replica
            .apply(&rows)
            .map_err(|e| format!("join at {at}: {e}"))?;
        tally.step_published(&applied, replica.folded(), replica.heads())?;
        *chain = applied.chain;
    }
    let next = replica.next();
    if next != tally.cut || next > target {
        return Err(format!("unpaired evidence after recovery at {next}"));
    }
    tally.gaps.push((start, next));
    Ok(replica)
}
