//! Custody and the sockets publish independently. The ledger chain names
//! one prefix. Each market input keeps its own publication and both clocks.
use super::{hex, Tally};
use intake::{
    bus::join::Follower,
    markets::{MarketCursor, Markets, Observed},
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, path::Path};
use tape::shm::changes::Made;
use view::{scoped_key, Stamp};

pub(super) use intake::markets::PublicationRun as Run;

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct Drain {
    pub cut: u64,
    pub end: u64,
    pub runs: Vec<Run>,
    // Cell reads may see a newer write than the changes feed. Identify
    // the contributing tape frames independently of physical slot numbers.
    pub reads: Vec<Coordinate>,
    pub read_digest: String,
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

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(super) struct Read {
    run: u64,
    begin: u64,
    end: u64,
    wall_ns: u64,
    monotonic_ns: u64,
    observations: String,
    last_receipt: Option<u64>,
    pub schedule: Vec<Drain>,
    gaps: Vec<(u64, u64, u64)>,
}

impl Read {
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
    pending: Option<(u64, usize, usize)>,
    schedule: Vec<Drain>,
    gaps: Vec<(u64, u64, u64)>,
}

/// Everything since the last acknowledged read travels with the delivered
/// cell versions. Drains that arrived during a solve belong to its successor.
#[derive(Serialize, Deserialize)]
pub(super) struct Retained {
    cursor: MarketCursor,
    begin: u64,
    latest: Option<u64>,
    last_ns: u64,
    schedule: Vec<Drain>,
    gaps: Vec<(u64, u64, u64)>,
}

impl Retained {
    pub(super) fn position(&self) -> (u64, u64) {
        self.cursor.position()
    }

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
        let source = Markets::resume(ring, self.cursor)
            .map_err(|why| format!("retained market at {run}/{end}: {why:?}"))?;
        Ok(Feed {
            source,
            begin: self.begin,
            run,
            latest: self.latest,
            last_ns: self.last_ns,
            pending: None,
            schedule: self.schedule,
            gaps: self.gaps,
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
    fn align(&mut self, actual: &mut [Drain], cited: &[Drain]) -> Result<(), String> {
        for (drain, expected) in actual.iter_mut().zip(cited) {
            if drain.read_digest != expected.read_digest {
                return Err(format!("market cell revisions differ at {}", drain.end));
            }
            for (Coordinate(local, ..), Coordinate(recorded, ..)) in drain.reads.iter_mut().zip(&expected.reads) {
                if *self.recorded.entry(*recorded).or_insert(*local) != *local
                    || *self.local.entry(*local).or_insert(*recorded) != *recorded
                {
                    return Err("inconsistent market cell mapping".into());
                }
                *local = *recorded;
            }
        }
        Ok(())
    }
}

impl Feed {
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

    pub(super) fn open(ring: &Path, resume: bool) -> Result<Self, String> {
        let source = if resume {
            Markets::open(ring)
        } else {
            Markets::open_oldest(ring)
        }
        .map_err(|e| format!("market changes: {e}"))?;
        Ok(Self {
            schedule: Vec::new(),
            pending: None,
            begin: source.position(),
            run: source.run(),
            source,
            latest: None,
            last_ns: 0,
            gaps: Vec::new(),
        })
    }

    pub(super) fn drain(
        &mut self,
        follower: &mut Follower,
        tally: &mut Tally,
    ) -> Result<bool, String> {
        let previous_gaps = self.gaps.len();
        let mut changed = Some(BTreeMap::new());
        let mut latest = self.latest;
        let mut last_ns = self.last_ns;
        let mut record = |made: Made| {
            latest = latest.max(Some(made.receipt));
            last_ns = last_ns.max(made.monotonic_ns);
        };
        let overlaid =
            tally.prediction.obs.overlay(
                follower.market_mut(),
                &mut self.source,
                |change| {
                    tally.prediction.fills.market_change(&change);
                    match change {
                        Observed::Book {
                            slot,
                            origin,
                            listing,
                            made,
                            ..
                        } => {
                            record(made);
                            if let Some(changed) = &mut changed {
                                changed.insert(slot, (origin, listing));
                            }
                        }
                        Observed::Print {
                            origin,
                            listing,
                            print,
                            made,
                        } => {
                            record(made);
                            use tape::shm::changes::Side;
                            let taker = match print.side {
                                Side::Buy => Some(super::Side::Buy),
                                Side::Sell => Some(super::Side::Sell),
                                Side::Unstated => None,
                            };
                            let price = view::q_at(print.price, print.price_scale);
                            let size = view::q_at(print.quantity, print.quantity_scale);
                            tally.prediction.fills.start_flow(made.monotonic_ns);
                            tally.prediction
                                .fills
                                .print(&origin, scoped_key(listing.id()), taker, &price, &size);
                            tally.prediction.rewards.print(
                                &origin,
                                &scoped_key(listing.id()),
                                &price,
                                &size,
                                made.monotonic_ns,
                            );
                        }
                        Observed::Series(tick) => record(tick.made),
                        Observed::Origin { made, .. }
                        | Observed::Ended { made, .. }
                        | Observed::Lifecycle { made, .. } => record(made),
                        Observed::Discontinuity { run, from, to } => {
                            self.gaps.push((run, from, to));
                            // A reread scores the final cells directly, including
                            // publications arriving after this discontinuity.
                            changed = None;
                            tally.prediction.rewards.interrupt();
                        }
                    }
                },
            )?;
        if self.source.run() != self.run {
            return Err("market run differs from exact follower".into());
        }
        self.latest = latest;
        self.last_ns = last_ns;
        let folded = follower.folded();
        let end = self.source.position();
        if overlaid.reread {
            tally.reset_market = true;
            // A discontinuity cleared all trials. Only publications since
            // the first retained print can start one, even on a full reread.
            for cell in folded.market.cells() {
                let Some(book) = &cell.book else { continue };
                if !tally.prediction
                    .rewards
                    .can_score(&cell.origin, book.updated_at.monotonic_ns)
                {
                    continue;
                }
                tally.prediction
                    .rewards
                    .observe_book(folded, &cell.origin, &cell.listing);
            }
        } else if let Some(changed) = changed {
            for (origin, listing) in changed.into_values() {
                tally.prediction.rewards.observe_book(folded, &origin, &listing);
            }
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
            self.schedule.push(Drain {
                cut: follower.view().cut_u64(),
                end,
                runs,
                reads,
                read_digest,
            });
        }
        Ok(changed)
    }

    pub(super) fn read(
        &mut self,
        follower: &mut Follower,
        tally: &mut Tally,
    ) -> Result<Read, String> {
        self.drain(follower, tally)?;
        let clock = tape::clock::now();
        if self.last_ns > clock.monotonic_ns {
            return Err("market evidence is in the future".into());
        }
        Ok(self.finish(tally, clock.wall_ns, clock.monotonic_ns))
    }

    fn finish(&mut self, tally: &Tally, wall_ns: u64, monotonic_ns: u64) -> Read {
        let end = self.source.position();
        self.pending = Some((end, self.schedule.len(), self.gaps.len()));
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
        }
    }

    // Only a durable decision advances the evidence boundary. A failed
    // valuation or submission leaves its drains for the next snapshot.
    // Drains arriving during the solve belong to the next decision too.
    pub(super) fn recorded(&mut self) -> Result<(), String> {
        let (end, drains, gaps) = self
            .pending
            .take()
            .ok_or("recorded decision without a market read")?;
        self.begin = end;
        self.schedule.drain(..drains);
        self.gaps.drain(..gaps);
        Ok(())
    }

    pub(super) fn verify(&mut self, tally: &Tally, cited: &Read, slots: &mut ReplaySlots) -> Result<(), String> {
        if self.last_ns > cited.monotonic_ns {
            return Err("market evidence is in the future".into());
        }
        let mut actual = self.finish(tally, cited.wall_ns, cited.monotonic_ns);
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
