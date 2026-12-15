//! Custody and the sockets publish independently. The ledger chain names
//! one prefix. Each market input keeps its own publication and both clocks.
use super::{hex, Tally};
use intake::{
    bus::Follower,
    markets::{Markets, Observed},
};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, path::Path};
use tape::shm::changes::{ChangesReader, Made, Taken};
use view::{scoped_key, Stamp};

// One changes publication can carry many books or prints. Its receipt
// can repeat (e.g. a disconnect retires the last frame's socket), so
// preserve the writer's boundaries as well as its sequence.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct Run(pub u64, pub u64, pub u64);

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq, Debug)]
pub(super) struct Drain {
    pub cut: u64,
    pub end: u64,
    pub runs: Vec<Run>,
    // Cell reads may see a newer write than the changes feed. Identify
    // the contributing tape frames independently of physical slot numbers.
    pub advanced: Vec<u64>,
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
    cursor: ChangesReader,
    scratch: Vec<Taken>,
    pending: Option<(u64, usize, usize)>,
    schedule: Vec<Drain>,
    gaps: Vec<(u64, u64, u64)>,
}

impl Feed {
    pub(super) fn open(ring: &Path, resume: bool) -> Result<Self, String> {
        let changes = ring.with_extension("changes");
        let mut cursor = if resume {
            ChangesReader::open(&changes)
        } else {
            ChangesReader::open_oldest(&changes)
        }
        .map_err(|e| e.to_string())?;
        let source = if resume {
            Markets::open(ring)
        } else {
            Markets::open_oldest(ring)
        }
        .map_err(|e| format!("market changes: {e}"))?;
        let mut scratch = Vec::new();
        while cursor.position() < source.position() {
            match cursor.next(&mut scratch) {
                Ok(true) => continue,
                Err(gap) if gap.to <= source.position() => continue,
                Err(gap) => return Err(format!("market startup cursor lost {gap:?}")),
                Ok(false) => return Err("unpublished market prefix at startup".into()),
            }
        }
        if cursor.run() != source.run() || cursor.position() != source.position() {
            return Err("market readers disagree at startup".into());
        }
        Ok(Self {
            cursor,
            scratch,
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
    ) -> Result<(), String> {
        let mut changed = Some(BTreeMap::new());
        let mut latest = self.latest;
        let mut last_ns = self.last_ns;
        let mut record = |made: Made| {
            latest = latest.max(Some(made.receipt));
            last_ns = last_ns.max(made.monotonic_ns);
        };
        let overlaid =
            tally.obs.overlay(
                follower.market_mut(),
                &mut self.source,
                |change| match change {
                    Observed::Book {
                        slot,
                        origin,
                        listing,
                        made,
                        ..
                    } => {
                        record(made);
                        if let Some(changed) = &mut changed {
                            changed.insert(slot, (origin, listing, made.receipt));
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
                        tally.fills.start_flow(made.monotonic_ns);
                        tally
                            .fills
                            .print(&origin, scoped_key(listing.id()), taker, &price, &size);
                        tally.rewards.print(
                            &origin,
                            &scoped_key(listing.id()),
                            &price,
                            &size,
                            made.monotonic_ns,
                        );
                    }
                    Observed::Series(tick) => {
                        tally
                            .dirty
                            .series
                            .insert((tick.name.party.clone(), tick.name.quantity.clone()));
                        record(tick.made);
                    }
                    Observed::Origin { made, .. }
                    | Observed::Ended { made, .. }
                    | Observed::Lifecycle { made, .. } => record(made),
                    Observed::Discontinuity { run, from, to } => {
                        self.gaps.push((run, from, to));
                        // A reread scores the final cells directly, including
                        // publications arriving after this discontinuity.
                        changed = None;
                        tally.rewards.interrupt();
                        tally.fills.interrupt();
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
        let mut advanced = Vec::new();
        if overlaid.reread {
            tally.dirty.reset = true;
            // A discontinuity cleared all trials. Only publications since
            // the first retained print can start one, even on a full reread.
            for cell in folded.market.cells() {
                let Some(book) = &cell.book else { continue };
                if !tally
                    .rewards
                    .can_score(&cell.origin, book.updated_at.monotonic_ns)
                {
                    continue;
                }
                tally
                    .rewards
                    .observe_book(folded, &cell.origin, &cell.listing);
            }
        } else if let Some(changed) = changed {
            for (slot, (origin, listing, receipt)) in changed {
                if let Some((_, made)) = self.source.revision(slot) {
                    if made.receipt != receipt {
                        advanced.push(made.receipt);
                    }
                }
                tally.rewards.observe_book(folded, &origin, &listing);
            }
        }
        if overlaid.reread || self.cursor.position() != end {
            let mut runs = Vec::with_capacity(overlaid.receipts);
            while self.cursor.position() < end {
                let from = self.cursor.position();
                match self.cursor.next(&mut self.scratch) {
                    Ok(true) => {
                        let made = self.scratch.first().ok_or("empty publication")?.made;
                        runs.push(Run(
                            made.receipt,
                            made.stream_id,
                            self.cursor.position() - from,
                        ));
                    }
                    Ok(false) => return Err("market cursor ahead of publication".into()),
                    Err(gap) if self.gaps.contains(&(self.run, gap.from, gap.to)) => continue,
                    Err(gap) => {
                        return Err(format!(
                            "schedule lost publications {}..{}",
                            gap.from, gap.to
                        ))
                    }
                }
            }
            if runs.len() != overlaid.receipts || self.cursor.position() != end {
                return Err("market publication schedule diverged during overlay".into());
            }
            if overlaid.reread {
                let delivered: std::collections::BTreeSet<_> =
                    runs.iter().map(|run| run.0).collect();
                let books = folded
                    .market
                    .cells()
                    .iter()
                    .filter_map(|cell| cell.book.as_ref().map(|book| book.cut));
                let ticks = folded.market.stream_ticks().values().map(|tick| tick.cut);
                advanced.extend(
                    books
                        .chain(ticks)
                        .filter(|receipt| !delivered.contains(receipt)),
                );
            }
            advanced.sort_unstable();
            advanced.dedup();
            self.schedule.push(Drain {
                cut: follower.view().cut_u64(),
                end,
                runs,
                advanced,
            });
        }
        Ok(())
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
            observations: hex(&tally.obs.digest()),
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

    pub(super) fn verify(&mut self, tally: &Tally, cited: &Read) -> Result<(), String> {
        if self.last_ns > cited.monotonic_ns {
            return Err("market evidence is in the future".into());
        }
        let actual = self.finish(tally, cited.wall_ns, cited.monotonic_ns);
        if actual != *cited {
            return Err(format!(
                "market publications differ at {}, cited {}",
                actual.end, cited.end
            ));
        }
        self.recorded()
    }
}
