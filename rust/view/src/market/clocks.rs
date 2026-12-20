//! One clock per currently selected market input. Continuity is local to
//! an origin, connection and epoch. A top is selected only without a full
//! book. A streamless observation stands on its own receipt.
//!
//! A book borrows its connection's newest publication as its clock only
//! where the venue numbers its deliveries: a frame on a sequenced stream
//! proves every earlier delivery of that stream arrived. A book the venue
//! states without a sequence proves only itself, so its clock is its own
//! publication, whatever its neighbours on the connection publish.
use super::{pages::Pages, Cell, Market};
use crate::{scoped_key, Key};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type BookKey = (String, Key);
type Series = (Key, Key);
type Socket = (String, u64, u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Stamp {
    stream: u64,
    epoch: u64,
    raw: u64,
    receipt: u64,
    /// The venue numbers this book's deliveries on its stream.
    sequenced: bool,
}

impl Stamp {
    fn selected(cell: &Cell) -> Option<Self> {
        if let Some(book) = &cell.book {
            return Some(Self {
                stream: book.stream_id,
                epoch: book.epoch,
                raw: book.updated_at.monotonic_ns,
                receipt: book.cut,
                sequenced: book.last_sequence.is_some(),
            });
        }
        cell.top.as_ref().map(|top| Self {
            stream: top.stream_id,
            epoch: top.epoch,
            raw: top.updated_at.monotonic_ns,
            receipt: top.cut,
            sequenced: top.sequence.is_some(),
        })
    }

    fn socket(&self, origin: &str) -> Option<Socket> {
        (self.stream != 0).then(|| (origin.to_owned(), self.stream, self.epoch))
    }
}

/// Immutable pricing, authorization and reaction evidence for one cut.
/// Revision counts freezes within the writer, including repeated ledger
/// cuts where the public market overlay has moved.
#[derive(Clone, Debug, Default)]
pub struct MarketClocks {
    pub cut: u64,
    pub revision: u64,
    /// Each book's market slot, by its names: stated when the slot first selects a
    /// publication, and never moved, since a slot names one book for the market's life.
    slots: Pages<BookKey, usize>,
    /// Each selected publication, by its book's slot: a frozen copy shares every page a
    /// later freeze leaves, and copies of the pages it moves hold no names.
    books: Pages<usize, Stamp>,
    latest: Pages<Socket, u64>,
    series: Pages<Series, (u64, u64)>,
    changed_series: Arc<BTreeSet<Series>>,
}

impl MarketClocks {
    pub fn at(market: &Market, cut: u64) -> Self {
        let mut index = MarketClockIndex::default();
        index.bootstrap(market, cut);
        Arc::unwrap_or_clone(index.current)
    }

    fn arrival(&self, origin: &str, stamp: Stamp) -> Option<u64> {
        match stamp.socket(origin) {
            Some(socket) if stamp.sequenced => self.latest.get(&socket).copied(),
            Some(_) | None => Some(stamp.raw),
        }
    }

    fn stamp(&self, key: &BookKey) -> Option<Stamp> {
        self.books.get(self.slots.get(key)?).copied()
    }

    pub fn observed(&self, key: &BookKey) -> Option<u64> {
        self.arrival(&key.0, self.stamp(key)?)
    }

    /// This book's own last publication monotonic timestamp, without borrowing a
    /// sequenced connection's newest timestamp.
    pub fn own_observed(&self, key: &BookKey) -> Option<u64> {
        self.stamp(key).map(|s| s.raw)
    }

    /// A streamless book has an independent freshness deadline.
    pub fn continuity(&self, key: &BookKey) -> Option<(u64, u64)> {
        let (_, stream, epoch) = self.stamp(key)?.socket(&key.0)?;
        Some((stream, epoch))
    }

    /// The connection `(stream, epoch)` whose newest publication this book
    /// borrows as its clock. `None` for unsequenced or streamless books,
    /// whose clock is their own publication stamp.
    pub fn shared_clock(&self, key: &BookKey) -> Option<(u64, u64)> {
        let stamp = self.stamp(key)?;
        if !stamp.sequenced {
            return None;
        }
        let (_, stream, epoch) = stamp.socket(&key.0)?;
        Some((stream, epoch))
    }

    /// Only the selected publication may borrow its socket's continuity.
    pub fn publication(
        &self,
        key: &BookKey,
        stream: u64,
        raw: u64,
        epoch: u64,
        exclusive_cut: u64,
    ) -> Option<u64> {
        let stamp = self.stamp(key)?;
        if (stamp.stream, stamp.raw, stamp.epoch) != (stream, raw, epoch)
            || stamp.receipt.checked_add(1)? != exclusive_cut
        {
            return None;
        }
        self.arrival(&key.0, stamp)
    }

    /// Includes newly ambiguous publications, even when no timestamp is usable.
    pub fn changed_series(&self) -> &BTreeSet<Series> {
        &self.changed_series
    }

    /// The same set, shared: a reader gathering it across freezes holds it without a copy.
    pub fn changed_series_shared(&self) -> Arc<BTreeSet<Series>> {
        Arc::clone(&self.changed_series)
    }

    pub fn stream(&self, key: &Series) -> Option<u64> {
        self.series.get(key).map(|&(ns, _)| ns)
    }

    /// A newer tick may have the same timestamp as the priced one.
    pub fn measurement(&self, key: &Series, exclusive_cut: u64) -> Option<u64> {
        let &(ns, receipt) = self.series.get(key)?;
        (receipt.checked_add(1)? == exclusive_cut).then_some(ns)
    }

    fn update_series(&mut self, market: &Market, key: &Series) {
        let (party, quantity) = key;
        let mut rows = market
            .stream_ticks()
            .range((party.clone(), quantity.clone(), String::new())..)
            .take_while(|((p, q, _), _)| p == party && q == quantity);
        match (rows.next(), rows.next()) {
            (Some((_, tick)), None) => self
                .series
                .insert(key.clone(), (tick.stamp.monotonic_ns, tick.cut)),
            _ => self.series.remove(key),
        }
    }
}

/// The only mutable clock producer. Removing a selected book can move the
/// socket clock backwards. Keep identical arrival stamps on distinct slots.
#[derive(Default)]
pub struct MarketClockIndex {
    current: Arc<MarketClocks>,
    members: BTreeMap<Socket, BTreeSet<(u64, usize)>>,
    /// The slots whose names the clocks hold.
    named: Vec<bool>,
}

impl MarketClockIndex {
    fn update(&mut self, slot: usize, cell: &Cell) {
        let snapshot = Arc::make_mut(&mut self.current);
        let next = Stamp::selected(cell);
        let old = snapshot.books.get(&slot).copied();
        if old == next {
            return;
        }
        if let Some(stamp) = old {
            if let Some(socket) = stamp.socket(&cell.origin) {
                let members = self.members.get_mut(&socket).expect("selected socket");
                members.remove(&(stamp.raw, slot));
                if let Some(&(last, _)) = members.last() {
                    // A shared page is copied on a write: write only a clock that moved.
                    if snapshot.latest.get(&socket) != Some(&last) {
                        snapshot.latest.insert(socket, last);
                    }
                } else {
                    self.members.remove(&socket);
                    snapshot.latest.remove(&socket);
                }
            }
        }
        if let Some(stamp) = next {
            if let Some(socket) = stamp.socket(&cell.origin) {
                let members = self.members.entry(socket.clone()).or_default();
                members.insert((stamp.raw, slot));
                let last = members.last().expect("published book").0;
                if snapshot.latest.get(&socket) != Some(&last) {
                    snapshot.latest.insert(socket, last);
                }
            }
            if self.named.get(slot) != Some(&true) {
                if slot >= self.named.len() {
                    self.named.resize(slot + 1, false);
                }
                self.named[slot] = true;
                snapshot.slots.insert((cell.origin.clone(), scoped_key(cell.listing.id())), slot);
            }
            snapshot.books.insert(slot, stamp);
        } else {
            snapshot.books.remove(&slot);
        }
    }

    fn bootstrap(&mut self, market: &Market, cut: u64) {
        let clocks = Arc::make_mut(&mut self.current);
        clocks.cut = cut;
        clocks.revision = 1;
        let mut series = BTreeSet::new();
        for (party, quantity, _) in market.stream_ticks().keys() {
            series.insert((party.clone(), quantity.clone()));
        }
        for key in &series {
            clocks.update_series(market, key);
        }
        clocks.changed_series = Arc::new(series);
        for (slot, cell) in market.cells().iter().enumerate() {
            self.update(slot, cell);
        }
    }

    /// Consume the same slot drain as the menu and the same changed series
    /// as reaction. A new writer starts with a new index.
    pub fn freeze(
        &mut self,
        market: &mut Market,
        cut: u64,
        changed: &BTreeSet<usize>,
    ) -> Arc<MarketClocks> {
        let series = std::mem::take(&mut market.changed.series);
        if self.current.revision == 0 {
            self.bootstrap(market, cut);
        } else {
            let clocks = Arc::make_mut(&mut self.current);
            clocks.cut = cut;
            clocks.revision = clocks
                .revision
                .checked_add(1)
                .expect("clock revision exhausted");
            for key in &series {
                clocks.update_series(market, key);
            }
            clocks.changed_series = Arc::new(series);
            for &slot in changed {
                self.update(slot, &market.cells()[slot]);
            }
        }
        self.current.clone()
    }
}
