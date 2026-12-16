//! The first selected publication opens coverage. Each later receipt that
//! changes this book counts once, even if the final touch is unchanged.
use super::{BookIndex, Event, Fills, Folded, Key};
use crate::outcome::observation::checkpoint::record;
use exact::name::Agreement;
use intake::markets::Observed;
use sha2_checkpoint::{Digest, Sha256};
use std::collections::BTreeMap;
use tape::shm::changes::Made;
use view::{Op, Transition};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Window {
    stream: u64,
    epoch: u64,
    start: u64,
    last: u64,
    receipt: u64,
    events: u64,
}

#[derive(Clone, Default)]
struct Origin {
    registries: BTreeMap<Vec<u8>, BTreeMap<Vec<u8>, Window>>,
    /// Last ordered book publication per socket, independent of direct reads.
    through: BTreeMap<u64, (u64, u64)>,
}

record!(Origin {
    registries,
    through
});

#[derive(Clone, Default)]
pub(super) struct Activity {
    books: BTreeMap<String, Origin>,
    evidence: Sha256,
}

record!(Window {
    stream,
    epoch,
    start,
    last,
    receipt,
    events
});
record!(Activity { books, evidence });

impl Activity {
    pub(super) fn digest(&self) -> [u8; 32] {
        self.evidence.clone().finalize().into()
    }

    fn identify(&mut self, tag: u8, origin: &str, listing: Option<&Agreement>) {
        self.evidence.update([tag]);
        let mut field = |bytes: &[u8]| {
            self.evidence.update(
                u64::try_from(bytes.len())
                    .expect("field length")
                    .to_le_bytes(),
            );
            self.evidence.update(bytes);
        };
        field(origin.as_bytes());
        if let Some(listing) = listing {
            field(listing.id().registry());
            field(listing.id().code());
        }
    }

    fn retire(&mut self, origin: &str, listing: &Agreement) {
        if self
            .books
            .get_mut(origin)
            .and_then(|books| books.registries.get_mut(listing.id().registry()))
            .and_then(|registry| registry.remove(listing.id().code()))
            .is_some()
        {
            self.identify(b'L', origin, Some(listing));
        }
    }

    fn retire_origin(&mut self, origin: &str) {
        if self.books.remove(origin).is_some() {
            self.identify(b'O', origin, None);
        }
    }

    fn retire_stream(&mut self, origin: &str, stream: u64) {
        if let Some(books) = self.books.get_mut(origin) {
            if books.through.remove(&stream).is_some() {
                for registry in books.registries.values_mut() {
                    registry.retain(|_, window| window.stream != stream);
                }
                self.identify(b'S', origin, None);
                self.evidence.update(stream.to_le_bytes());
            }
        }
    }

    // Existing books update in place, without cloning the scoped key on every tick.
    pub(super) fn publish(&mut self, origin: &str, listing: &Agreement, epoch: u64, made: Made) {
        let books = match self.books.get_mut(origin) {
            Some(books) => books,
            None => self.books.entry(origin.to_owned()).or_default(),
        };
        let registry = listing.id().registry();
        let code = listing.id().code();
        let entries = match books.registries.get_mut(registry) {
            Some(entries) => entries,
            None => books.registries.entry(registry.to_owned()).or_default(),
        };
        let next = Window {
            stream: made.stream_id,
            epoch,
            start: made.monotonic_ns,
            last: made.monotonic_ns,
            receipt: made.receipt,
            events: 0,
        };
        if let Some(old) = entries.get_mut(code) {
            if old.stream == next.stream
                && old.epoch == next.epoch
                && old.last <= next.last
                && old.receipt <= next.receipt
            {
                if old.receipt == next.receipt {
                    return;
                }
                // Strictly increasing receipts bound the count by next.receipt.
                *old = Window {
                    start: old.start,
                    events: old.events + 1,
                    ..next
                };
            } else {
                *old = next;
            }
        } else {
            entries.insert(code.to_owned(), next);
        }
        books.through.insert(next.stream, (epoch, next.last));
        self.identify(b'B', origin, Some(listing));
        for n in [next.stream, epoch, next.receipt, next.last] {
            self.evidence.update(n.to_le_bytes());
        }
    }

    /// Count only a continuously observed span. A direct read can be ahead
    /// of the ordered feed, but it cannot extend that feed's coverage.
    pub(super) fn span(&self, name: &(String, Key), books: &BookIndex) -> Option<(u64, u64)> {
        let origin = self.books.get(&name.0)?;
        let (registry, code) = &name.1;
        let window = origin.registries.get(registry)?.get(code)?;
        let through = match books.clocks.continuity(name) {
            None if window.stream == 0 => window.last,
            Some((stream, epoch)) if (stream, epoch) == (window.stream, window.epoch) => {
                let &(ordered_epoch, ordered) = origin.through.get(&stream)?;
                if ordered_epoch != epoch {
                    return None;
                }
                ordered.min(books.observed(name)?)
            }
            Some(_) | None => return None,
        };
        if through < window.last {
            return None;
        }
        let duration = through.checked_sub(window.start)?;
        (duration > 0).then_some((window.events, duration))
    }
}

impl Fills {
    /// Observe the ordered feed before its book writes are coalesced. The
    /// discontinuity also revokes all open fill observations.
    pub fn market_change(&mut self, change: &Observed) {
        match change {
            Observed::Book {
                origin,
                listing,
                top,
                made,
                ..
            } => {
                if top.held {
                    self.activity.publish(origin, listing, top.epoch, *made);
                } else {
                    self.activity.retire(origin, listing);
                }
            }
            Observed::Origin { origin, .. } => self.activity.retire_origin(origin),
            Observed::Ended {
                origin, listing, ..
            }
            | Observed::Lifecycle {
                origin, listing, ..
            } => {
                self.activity.retire(origin, listing);
            }
            Observed::Discontinuity { .. } => self.interrupt(),
            Observed::Print { .. } | Observed::Series(_) => {}
        }
    }

    /// In tape-order shadow mode books arrive in transitions instead of
    /// shared cells. Only an accepted update of the selected book counts.
    pub fn transition_books(&mut self, folded: &Folded, transition: &Transition) {
        for op in &transition.ops {
            if let Op::RetireSessionBooks = op {
                self.interrupt();
            }
            if let Op::RetireSubscription {
                origin, listing, ..
            } = op
            {
                self.activity.retire(origin, listing);
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                self.activity.retire_stream(origin, *stream_id);
            }
            let Some(event) = op.event() else { continue };
            if let Event::Maintenance { origin, .. } = event {
                self.activity.retire_origin(origin);
            }
            if let Event::LifecycleSignal { origin, target, .. } = event {
                self.activity.retire(origin, target);
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                let selected = folded.market.cell_of(origin, listing).and_then(|cell| {
                    match (&cell.book, &cell.top) {
                        (Some(book), _) => Some((book.stream_id, book.epoch, book.cut)),
                        (None, Some(top)) => Some((top.stream_id, top.epoch, top.cut)),
                        (None, None) => None,
                    }
                });
                let Some((stream_id, epoch, receipt)) = selected else {
                    self.activity.retire(origin, listing);
                    continue;
                };
                if receipt == transition.cut {
                    self.activity.publish(
                        origin,
                        listing,
                        epoch,
                        Made {
                            stream_id,
                            receipt,
                            monotonic_ns: transition.stamp.monotonic_ns,
                            wall_ns: transition.stamp.wall_ns,
                        },
                    );
                }
            }
        }
    }
}
