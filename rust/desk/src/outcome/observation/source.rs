//! What the observation head reads of the market and the ledger at one cut: the published
//! series, the books and their listings, and the ledger clock's bound. The fold thread's view
//! states them; so does the pricing worker's snapshot of the tradable projection, which is all
//! the worker reads.

use exact::name::Agreement;
use std::borrow::Cow;
use std::collections::BTreeMap;
use view::{market::Cell, state::StreamTickKey, Key, Listing, StreamTickState};

pub trait Source: Sync {
    /// Every published series value the market holds.
    fn stream_ticks(&self) -> &BTreeMap<StreamTickKey, StreamTickState>;
    /// The book at market slot `slot`.
    fn cell_at(&self, slot: usize) -> Option<&Cell>;
    /// `origin`'s book of `listing`.
    fn cell_of(&self, origin: &str, listing: &Agreement) -> Option<&Cell>;
    /// Every market slot holding a book of the listing keyed `key`, at any origin.
    fn slots_of(&self, key: &Key) -> Vec<usize>;
    /// The listing's resolved declaration.
    fn listing(&self, listing: &Agreement) -> Option<Cow<'_, Listing>>;
    /// The bound the ledger clock states on the instant it reads.
    fn clock_bound_ns(&self) -> Option<u64>;
}

impl Source for view::Folded {
    fn stream_ticks(&self) -> &BTreeMap<StreamTickKey, StreamTickState> {
        self.market.stream_ticks()
    }

    fn cell_at(&self, slot: usize) -> Option<&Cell> {
        self.market.cell(slot)
    }

    fn cell_of(&self, origin: &str, listing: &Agreement) -> Option<&Cell> {
        self.market.cell(self.market.slot(origin, listing)?)
    }

    fn slots_of(&self, key: &Key) -> Vec<usize> {
        self.market.cells().iter().enumerate()
            .filter(|(_, cell)| view::scoped_key(cell.listing.id()) == *key)
            .map(|(slot, _)| slot)
            .collect()
    }

    fn listing(&self, listing: &Agreement) -> Option<Cow<'_, Listing>> {
        self.view.listing(listing).map(Cow::Owned)
    }

    fn clock_bound_ns(&self) -> Option<u64> {
        self.view.clock_bound_ns()
    }
}

impl Source for crate::outcome::menu::PricingSnapshot {
    fn stream_ticks(&self) -> &BTreeMap<StreamTickKey, StreamTickState> {
        &self.ticks
    }

    fn cell_at(&self, slot: usize) -> Option<&Cell> {
        self.index.cell_at(slot).or_else(|| self.drivers.cell_at(slot)).map(|cell| &**cell)
    }

    fn cell_of(&self, origin: &str, listing: &Agreement) -> Option<&Cell> {
        let name = (origin.to_owned(), view::scoped_key(listing.id()));
        self.index.cell(&name).or_else(|| self.drivers.cell(&name)).map(|cell| &**cell)
    }

    fn slots_of(&self, key: &Key) -> Vec<usize> {
        self.index.slots(key).chain(self.drivers.slots(key)).collect()
    }

    fn listing(&self, listing: &Agreement) -> Option<Cow<'_, Listing>> {
        let key = view::scoped_key(listing.id());
        for slot in self.index.slots(&key) {
            let Some(cell) = self.index.cell_at(slot) else { continue };
            if let Some(found) = self.listing(&(cell.origin.clone(), key.clone())) {
                return Some(Cow::Borrowed(found));
            }
        }
        for slot in self.drivers.slots(&key) {
            let Some(cell) = self.drivers.cell_at(slot) else { continue };
            if let Some(found) = self.drivers.listing(&(cell.origin.clone(), key.clone())) {
                return Some(Cow::Borrowed(found));
            }
        }
        None
    }

    fn clock_bound_ns(&self) -> Option<u64> {
        self.clock_bound_ns
    }
}
