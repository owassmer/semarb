//! Consume the publication itself. The complete receipt, including its last
//! invalidation, must be applied before a region can offer an order.
use super::{Executor, Publication, Slot, Update};
use crate::hot_path::{State, Trigger};
use std::collections::BTreeMap;
use tape::shm::{
    cells::{CellRead, CellsReader, PreparedBook, SeriesValue},
    changes::{Change, ChangesReader, Made, Taken, Top, VisitError},
};
use view::{GuardSource, MarketRead, Stamp};

pub struct Live {
    executor: Executor,
    run: u64,
    next: u64,
    origins: BTreeMap<u32, Vec<u32>>,
    initial: BTreeMap<Slot, u64>,
    books: BTreeMap<u32, PreparedBook>,
    book: CellRead,
    series: SeriesValue,
}

impl Executor {
    /// Resolve slot identities on publication, before the first fast-path read. The feed
    /// cursor is the position directly after the supplied snapshot, or the first
    /// publication itself for a subscription seeded by its initial change.
    pub fn attach(self, cells: &mut CellsReader, position: u64) -> Result<Live, &'static str> {
        let mut origins = BTreeMap::<u32, Vec<u32>>::new();
        for subs in self.by_slot.values() {
            let read = &self.reads[self.subscriptions[subs[0]].witness];
            if read.run != cells.run() {
                return Err("market snapshot is from another writer run");
            }
            let slot = match &read.source {
                GuardSource::Book { origin, listing } => {
                    let origin_slot = cells.slot(origin, b"", b"").ok_or("missing origin mark")?;
                    origins.entry(origin_slot).or_default().push(read.slot);
                    cells.slot(origin, listing.id().registry(), listing.id().code())
                }
                GuardSource::Stream { party, quantity } => {
                    let label = read
                        .stream_label
                        .as_ref()
                        .ok_or("series has no declared label")?;
                    cells.series(
                        (party.id().registry(), party.id().code()),
                        (quantity.id().registry(), quantity.id().code()),
                        label.as_bytes(),
                    )
                }
            };
            if slot != Some(read.slot) {
                return Err("market snapshot is bound to a different source");
            }
        }
        Ok(Live {
            executor: self,
            run: cells.run(),
            next: position,
            origins,
            initial: BTreeMap::new(),
            books: BTreeMap::new(),
            book: CellRead {
                bids: Vec::with_capacity(1),
                asks: Vec::with_capacity(1),
                ..CellRead::default()
            },
            series: SeriesValue::default(),
        })
    }

    fn publication(&self, address: Slot, made: Made) -> Option<Publication> {
        let index = *self.by_slot.get(&address)?.first()?;
        let observed = &self.reads[self.subscriptions[index].witness];
        Some(Publication {
            run: observed.run,
            slot: observed.slot,
            stream_id: (made.stream_id != 0).then_some(made.stream_id),
            generation: observed.generation,
            version: observed.version,
            cut: made.receipt.checked_add(1)?,
            stamp: Stamp {
                wall_ns: made.wall_ns,
                monotonic_ns: made.monotonic_ns,
            },
        })
    }
}

impl Live {
    pub fn state(&self, index: usize) -> Option<State> {
        self.executor.state(index)
    }

    pub fn gap(&mut self) {
        self.executor.gap();
    }

    /// Read the initial images once, before recording the grant. The already
    /// open feed covers any changes under these reads. No order can be offered
    /// while this policy is being prepared.
    pub fn prime(&mut self, cells: &mut CellsReader) -> Result<(), &'static str> {
        self.executor.reactor.prepare();
        if self.run != cells.run() || !self.initial.is_empty() {
            self.gap();
            return Err("invalid market activation");
        }
        let exec = &mut self.executor;
        for (&slot, indices) in &exec.by_slot {
            // A retired or racing cell invalidates every act that needs it.
            // Unrelated orders still have an intact feed and a funded grant.
            let mut retire = || {
                for &idx in indices {
                    exec.reactor
                        .withdraw_key(exec.subscriptions[idx].condition.key);
                }
            };
            let (seq, made) = match slot {
                Slot::Book(index) => {
                    if !cells.read(index, &mut self.book) {
                        retire();
                        continue;
                    }
                    let b = &self.book;
                    let binding = &exec.reads[exec.subscriptions[indices[0]].witness];
                    let GuardSource::Book { origin, .. } = &binding.source else {
                        return Err("book slot has a series source");
                    };
                    let owner = cells.slot(origin, b"", b"").ok_or("missing origin")?;
                    let Some(prepared) = cells.prepare_book(index, owner, b.epoch, b.seq) else {
                        retire();
                        continue;
                    };
                    self.books.insert(index, prepared);
                    (
                        b.seq,
                        Made {
                            receipt: b.receipt,
                            stream_id: b.stream_id,
                            wall_ns: b.wall_ns,
                            monotonic_ns: b.monotonic_ns,
                        },
                    )
                }
                Slot::Series(index) => {
                    if !cells.read_series(index, &mut self.series) {
                        retire();
                        continue;
                    }
                    let s = &self.series;
                    (
                        s.seq,
                        Made {
                            receipt: s.receipt,
                            stream_id: s.stream_id,
                            wall_ns: s.wall_ns,
                            monotonic_ns: s.monotonic_ns,
                        },
                    )
                }
            };
            let p = exec
                .publication(slot, made)
                .ok_or("activation receipt overflow")?;
            let update = match slot {
                Slot::Book(_) => Update::Book(p, &self.book),
                Slot::Series(_) => Update::Series(p, &self.series),
            };
            self.initial.insert(slot, seq);
            for &idx in indices {
                let sub = &mut exec.subscriptions[idx];
                let read = &mut exec.reads[sub.witness];
                // Same seqlock must still cite the priced receipt. A later initial
                // image is admissible only within the original grant's lineage and age.
                if seq > read.cell_sequence
                    && p.cut > read.cut
                    && p.stamp.monotonic_ns >= read.stamp.monotonic_ns
                {
                    sub.cursor.next = Some(seq);
                    sub.initialized = true;
                }
                exec.pending.push(sub.read(p, &update, read));
            }
        }
        exec.pending.sort_unstable_by_key(|change| change.cut);
        exec.dispatch(tape::clock::now().monotonic_ns, |_, _| {
            unreachable!("unrecorded grant")
        })?;
        exec.pending.clear();
        Ok(())
    }

    /// Disable an entire alternative before its first possible exercise.
    pub fn withdraw_region(&mut self, index: usize) -> Result<(), &'static str> {
        self.executor.reactor.withdraw_region(index)
    }

    /// The commit acknowledgement authorizes only the most recent coherent
    /// state, never a crossing which reversed while the grant was pending.
    pub fn authorize(
        &mut self,
        mut emit: impl FnMut(Trigger<'_>, &[MarketRead]),
    ) -> Result<(), &'static str> {
        let exec = &mut self.executor;
        exec.reactor
            .authorize(tape::clock::now().monotonic_ns, |trigger| {
                let range = super::witness_range(&exec.subscriptions, &trigger);
                emit(trigger, &exec.reads[range]);
            })
    }

    /// Stage one whole publication directly from shared memory. No per-run
    /// scratch space is needed, including for a many-instrument frame.
    pub fn poll(
        &mut self,
        feed: &mut ChangesReader,
        mut emit: impl FnMut(Trigger<'_>, &[MarketRead]),
    ) -> Result<bool, VisitError<&'static str>> {
        if self.executor.reactor.revoked()
            || feed.run() != self.run
            || feed.position() != self.next
        {
            self.gap();
            return Err(VisitError::Rejected("market feed is discontinuous"));
        }
        let result = feed.visit(|entry, last| {
            if entry.made.receipt == u64::MAX {
                return Err("market receipt overflow");
            }
            // Lifecycle and book changes can cite the same slot in a frame.
            // stage withdraws that slot before any predicate is exercised.
            self.stage(entry);
            if last {
                let exec = &mut self.executor;
                if !exec.pending.is_empty() {
                    exec.finish(tape::clock::now().monotonic_ns, &mut emit)?;
                    exec.pending.clear();
                }
            }
            Ok(())
        });
        match result {
            Ok(advanced) => {
                if advanced {
                    self.next = feed.position();
                }
                let exec = &mut self.executor;
                if exec.reactor.waiting() {
                    exec.reactor
                        .apply(&[], tape::clock::now().monotonic_ns, |trigger| {
                            let range = super::witness_range(&exec.subscriptions, &trigger);
                            emit(trigger, &exec.reads[range]);
                        })
                        .map_err(VisitError::Rejected)?;
                }
            }
            Err(_) => self.gap(),
        }
        result
    }

    fn stage(&mut self, entry: Taken) {
        let made = entry.made;
        let exec = &mut self.executor;
        match entry.change {
            Change::Book {
                slot,
                cell_seq,
                top,
            } => {
                let address = Slot::Book(slot);
                let Some(p) = exec.publication(address, made) else {
                    return;
                };
                if self
                    .initial
                    .get(&address)
                    .is_some_and(|seen| cell_seq <= *seen)
                {
                    return;
                }
                let Some(book) = self.books.get(&slot) else {
                    exec.stage(&Update::WithdrawBook(p));
                    return;
                };
                if !top.held || !book.active() {
                    exec.stage(&Update::WithdrawBook(p));
                    return;
                }
                write_touch(&mut self.book, top, cell_seq, made);
                exec.stage(&Update::Published(p, &self.book, book, made));
            }
            Change::Series {
                slot,
                cell_seq,
                value,
            } => {
                if self
                    .initial
                    .get(&Slot::Series(slot))
                    .is_some_and(|seen| cell_seq <= *seen)
                {
                    return;
                }
                let Some(p) = exec.publication(Slot::Series(slot), made) else {
                    return;
                };
                // Every entry contains the exact value and clocks of this
                // publication, even when the next tick has reversed the move.
                self.series = SeriesValue {
                    value: value.units,
                    scale: value.scale,
                    flags: value.flags,
                    valid_ns: value.valid_ns,
                    seq: cell_seq,
                    receipt: made.receipt,
                    stream_id: made.stream_id,
                    wall_ns: made.wall_ns,
                    monotonic_ns: made.monotonic_ns,
                };
                exec.stage(&Update::Series(p, &self.series));
            }
            Change::Ended { slot } | Change::Lifecycle { slot, .. } => {
                if let Some(p) = exec.publication(Slot::Book(slot), made) {
                    exec.stage(&Update::WithdrawBook(p));
                }
            }
            Change::Origin { slot, .. } => {
                if let Some(books) = self.origins.get(&slot) {
                    for &book in books {
                        if let Some(p) = exec.publication(Slot::Book(book), made) {
                            exec.stage(&Update::WithdrawBook(p));
                        }
                    }
                }
            }
            // QuoteGuard reads displayed levels and series. A print by itself
            // is not a new publication of the displayed quantity.
            Change::Print { .. } => {}
        }
    }
}

fn write_touch(book: &mut CellRead, top: Top, seq: u64, made: Made) {
    book.receipt = made.receipt;
    book.wall_ns = made.wall_ns;
    book.monotonic_ns = made.monotonic_ns;
    book.stream_id = made.stream_id;
    book.epoch = top.epoch;
    book.seq = seq;
    book.flags = tape::shm::cells::NO_SEQUENCE;
    book.bids.clear();
    book.asks.clear();
    if let Some(level) = top.bid {
        book.bid_scales = (level.price_scale, level.quantity_scale);
        book.bids.push((level.price, level.quantity));
    }
    if let Some(level) = top.ask {
        book.ask_scales = (level.price_scale, level.quantity_scale);
        book.asks.push((level.price, level.quantity));
    }
}
