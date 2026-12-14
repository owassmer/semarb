//! What a read of a price is stated from (`latent/HORIZONS.md`, section 3): each listing's grid,
//! as the panel prices orders on it, kept until the venue restates the listing or its terms; and
//! an observation's quotes on it, exactly: the bid, the ask and the last print, each with the
//! venue's step there.
use desk::markout::Grid;
use exact::{name::Agreement, num::Q};
use latent::world::Quote;
use std::{collections::BTreeMap, sync::Arc};
use view::{scoped_key, Event, Folded, Key, Transition, View};

#[derive(Default)]
pub(super) struct Grids {
    by: BTreeMap<(String, Key), Option<Arc<Grid>>>,
    /// The last print of each listing, exactly.
    prints: BTreeMap<(String, Key), Q>,
    /// Grids that did not resolve, by why.
    pub refused: BTreeMap<String, u64>,
}
impl Grids {
    /// Take a transition: a restated listing or venue term drops every grid held, and a print is
    /// its listing's last.
    pub(super) fn note(&mut self, t: &Transition) {
        for event in t.events() {
            if let Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::VenueTermDeclared(_) = event
            {
                self.by.clear();
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                ..
            } = event
            {
                self.prints
                    .insert((origin.clone(), scoped_key(listing.id())), price.clone());
            }
        }
    }
    /// The grid `listing` is priced on at `origin`, where it resolves.
    pub(super) fn of(&mut self, view: &View, origin: &str, listing: &Agreement) -> Option<Arc<Grid>> {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        if let Some(held) = self.by.get(&key) {
            return held.clone();
        }
        let grid = match Grid::of(view, origin, listing) {
            Ok(grid) => Some(Arc::new(grid)),
            Err(why) => {
                *self.refused.entry(why).or_default() += 1;
                None
            }
        };
        self.by.insert(key, grid.clone());
        grid
    }
    /// The quotes of `listing` at `origin` as of the book at `book_seq` (its bid and ask) and its
    /// last print, each with the step of its grid there; none where the grid does not resolve or
    /// does not hold the price.
    pub(super) fn quotes(
        &mut self,
        folded: &Folded,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> [Option<Quote>; 3] {
        let Some(grid) = self.of(&folded.view, origin, listing) else {
            return [None, None, None];
        };
        let quote = |price: Option<Q>| {
            price.and_then(|price| grid.step_at(&price).map(|tick| Quote { price, tick }))
        };
        let (bid, ask) = match book_seq {
            Some(seq) => match folded.market.book(origin, listing).filter(|b| b.cut == seq) {
                Some(b) => (b.bids.first(), b.asks.first()),
                None => match folded.market.top(origin, listing).filter(|t| t.cut == seq) {
                    Some(t) => (t.bids.first(), t.asks.first()),
                    None => (None, None),
                },
            },
            None => (None, None),
        };
        let print = self
            .prints
            .get(&(origin.to_owned(), scoped_key(listing.id())))
            .cloned();
        [
            quote(bid.map(|level| level.price)),
            quote(ask.map(|level| level.price)),
            quote(print),
        ]
    }
}
