//! Ended listings leave the state.
//!
//! A listing has ended when a final determination, a settlement's finality or a finalized
//! lifecycle says so ([`Event::ends`]): nothing is traded on it after. Held forever, ended
//! listings come to fill the state: on tape-20261214T0536Z, 430,000 of 974,000 listings had ended
//! by its 30th million receipt, most of them Kalshi's cross-category combinations. So an ended
//! listing retires: its declaration, its code and the names only it held leave the state, and its
//! key is kept as retired, so a later event restating it (a crawl of settled events declaring it
//! again, a late lifecycle signal, a forecast) changes nothing ([`Event::restates_listing`]).
//!
//! Its outcome stays: its determination and lifecycle records, which a venue goes on refining
//! after the event that ended it. Kalshi's lifecycle stream states a final determination at the
//! settle with no stated underlying, and its market record states `expiration_value` when a crawl
//! next reads it, receipts later; a conflicting final marks the determination disputed. So a
//! determination or a settlement's finality still applies to a retired listing. The digests of
//! what declared it stay too, and go on being recorded as the venue restates it: capture records
//! a catalog page only when it says something the state has not been told
//! ([`View::last_declared`]), so without them every later crawl of settled events would be
//! recorded, folded and stored again.
//!
//! A listing any record of our accounts or orders has named is pinned and never retires
//! ([`Event::pins`]): our custody may need its terms at any later step, as a settlement's
//! posting or a fee's terms. For an origin that keeps our history (the word has it in custody,
//! or its venue terms state our cash history there), retirement also waits until every account
//! of it has stated its first position inventory and every history stream its cash-history terms
//! require, so a listing our history names is pinned before it can retire, whichever arrives
//! first: a crawl of settled events, or our history naming one of them. An origin with neither
//! is a public one, with no history of ours, and its ended listings retire at once.
//!
//! A listing retires at the first receipt after the one that ended it: every reader of that
//! receipt's step still finds it with its determination. Retirement is made by the state as it
//! applies each event, so the publisher and every replica retire the same listings at the same
//! receipt. The market retires an ended listing's cell by its own reading of the same events,
//! pinned or not, since nothing trades on an ended listing ([`crate::Market::is_retired`]).

use std::collections::{BTreeMap, BTreeSet};

use exact::name::Agreement;

use super::{Key, View};
use crate::event::{scoped_key, Event};
use crate::terms::VenueTermRule;

/// What retirement holds: the pinned, the ended not yet retired, and the retired.
#[derive(Clone, Default)]
pub(crate) struct Retirement {
    /// Every listing a record of our accounts or orders has named.
    pinned: BTreeSet<Key>,
    /// Ended listings not yet retired, by the receipt that ended them.
    ended: BTreeSet<(u64, Key)>,
    /// Ended listings of an origin in custody whose accounts have not yet stated their first
    /// inventory and histories, by origin.
    waiting: BTreeMap<String, BTreeSet<Key>>,
    /// The receipt retirement last went through.
    swept: u64,
    retired: BTreeSet<Key>,
    /// How many names the table held when it was last compacted ([`View::compact_names`]).
    names_kept: u64,
    /// How many listings have retired since.
    retired_since_kept: u64,
}
crate::encoding::record!(Retirement { pinned, ended, waiting, swept, retired, names_kept, retired_since_kept });

impl Retirement {
    /// How many listings are pinned, ended and waiting, and retired.
    pub(crate) fn held(&self) -> (usize, usize, usize) {
        let waiting = self.ended.len() + self.waiting.values().map(BTreeSet::len).sum::<usize>();
        (self.pinned.len(), waiting, self.retired.len())
    }
}

impl View {
    /// Whether `listing` ended and retired from the state: its declaration and code are no longer
    /// held, and a restatement of it changes nothing. Its outcome, the determination and lifecycle
    /// records, is still held and still refined.
    pub fn is_retired(&self, listing: &Agreement) -> bool {
        self.retirement.retired.contains(&scoped_key(listing.id()))
    }

    /// Whether `listing` is pinned: a record of our accounts or orders named it.
    pub fn is_pinned(&self, listing: &Agreement) -> bool {
        self.retirement.pinned.contains(&scoped_key(listing.id()))
    }

    /// Whether this event restates a retired listing, so applying it changes nothing.
    pub(super) fn restates_retired(&self, event: &Event) -> bool {
        event
            .restates_listing()
            .is_some_and(|listing| self.retirement.retired.contains(&scoped_key(listing.id())))
    }

    /// Pin every listing `event` names for our accounts or orders, and note the listing it ends,
    /// unless it has already retired (a later final refining its outcome).
    pub(super) fn note_retirement(&mut self, cut: u64, event: &Event) {
        let pinned = &mut self.retirement.pinned;
        event.pins(&mut |listing| {
            pinned.insert(scoped_key(listing.id()));
        });
        if let Some(listing) = event.ends() {
            let key = scoped_key(listing.id());
            if !self.retirement.pinned.contains(&key) && !self.retirement.retired.contains(&key) {
                self.retirement.ended.insert((cut, key));
            }
        }
    }

    /// Pin `listing`: a record of our accounts or orders named it.
    pub(super) fn pin(&mut self, listing: &Agreement) {
        self.retirement.pinned.insert(scoped_key(listing.id()));
    }

    /// Pin a listing named by its key.
    pub(super) fn pin_key(&mut self, key: &Key) {
        self.retirement.pinned.insert(key.clone());
    }

    /// Retire the listings that ended at receipts before `cut`, once per receipt: each one not
    /// pinned, whose origin is not in custody or whose origin's accounts have stated their first
    /// inventory and histories; the others of an origin in custody wait for that.
    pub(super) fn retire_ended(&mut self, cut: u64) {
        if cut <= self.retirement.swept {
            return;
        }
        self.retirement.swept = cut;
        while let Some((at, key)) = self.retirement.ended.first().cloned() {
            if at >= cut {
                break;
            }
            self.retirement.ended.remove(&(at, key.clone()));
            if self.retirement.pinned.contains(&key) {
                continue;
            }
            match self.history_origin_of(&key.0) {
                None => self.retire_listing(&key),
                Some(origin) => {
                    if self.accounts_stated(&origin) {
                        self.retire_listing(&key);
                    } else {
                        self.retirement.waiting.entry(origin).or_default().insert(key);
                    }
                }
            }
        }
        if !self.retirement.waiting.is_empty() {
            let ready: Vec<String> = self
                .retirement
                .waiting
                .keys()
                .filter(|origin| self.accounts_stated(origin))
                .cloned()
                .collect();
            for origin in ready {
                for key in self.retirement.waiting.remove(&origin).into_iter().flatten() {
                    if !self.retirement.pinned.contains(&key) {
                        self.retire_listing(&key);
                    }
                }
            }
        }
        self.compact_names();
    }

    /// Compact the names table once it holds twice the names it kept when it was last
    /// compacted, or once as many listings have retired since as are now held: the names a
    /// retired listing alone held, and those a declaration replaced, go. Every stored listing,
    /// agreement and listing code is renumbered to the kept names' places, in the old numbers'
    /// order. Each compaction costs the live table's size, and comes after the table has doubled
    /// or the listings have turned over, so its cost per name or per retirement is bounded; the
    /// publisher and every replica compact at the same receipt.
    fn compact_names(&mut self) {
        let held = u64::try_from(self.names.len()).expect("a count fits u64");
        let live = u64::try_from(self.listings.len()).expect("a count fits u64");
        let doubled = held / 2 >= self.retirement.names_kept.max(1);
        let turned_over = self.retirement.retired_since_kept > 0 && self.retirement.retired_since_kept >= live;
        if !(doubled || turned_over) {
            return;
        }
        let mut live = vec![false; self.names.len()];
        {
            let mut mark = |number: &mut u32| {
                live[usize::try_from(*number).expect("a name's number fits usize")] = true;
            };
            for listing in self.listings.values_mut() {
                listing.each_number(&mut mark);
            }
            for agreement in self.agreements.values_mut() {
                agreement.each_number(&mut mark);
            }
            for &(code, registry) in &self.listing_codes {
                let (mut code, mut registry) = (code, registry);
                mark(&mut code);
                mark(&mut registry);
            }
        }
        let renumbered = self.names.keep(&live);
        let new = |number: u32| -> u32 {
            renumbered[usize::try_from(number).expect("a name's number fits usize")].expect("a live name kept its number")
        };
        let mut apply = |number: &mut u32| *number = new(*number);
        for listing in self.listings.values_mut() {
            listing.each_number(&mut apply);
        }
        for agreement in self.agreements.values_mut() {
            agreement.each_number(&mut apply);
        }
        self.listing_codes = self.listing_codes.iter().map(|&(code, registry)| (new(code), new(registry))).collect();
        self.retirement.names_kept = u64::try_from(self.names.len()).expect("a count fits u64");
        self.retirement.retired_since_kept = 0;
    }

    /// The origin whose listings are of `registry`, where it keeps our history: the word has it
    /// in custody, or its venue terms state our cash history there.
    fn history_origin_of(&self, registry: &[u8]) -> Option<String> {
        let custody = self.word.iter().flat_map(|word| word.custody.keys());
        // Cash-history terms are structural, so the reward periods are never walked here.
        let stated = self
            .all_structural_venue_terms()
            .filter(|record| matches!(record.rule, VenueTermRule::CashHistoryStreams(_)))
            .map(|record| &record.origin);
        custody
            .chain(stated)
            .find(|origin| super::stored::registry_belongs_to(registry, origin))
            .cloned()
    }

    /// Whether every account of `origin` has stated its first position inventory, every history
    /// stream its cash-history terms require, and, where a keeper holds the account, its
    /// executions: then a listing our records name is pinned.
    fn accounts_stated(&self, origin: &str) -> bool {
        let mut accounts: BTreeSet<&str> = self
            .account_positions
            .keys()
            .filter(|(at, _)| at == origin)
            .map(|(_, account)| account.as_str())
            .collect();
        accounts.extend(self.accounts.values().filter(|ledger| ledger.origin == origin).map(|ledger| ledger.account.as_str()));
        if accounts.is_empty() {
            return false;
        }
        let Some(at) = self.current_utc() else { return false };
        let Some(spec) = self.cash_history_spec(origin, &at) else { return false };
        accounts.into_iter().all(|account| {
            let inventory = self
                .account_positions
                .get(&(origin.to_owned(), account.to_owned()))
                .is_some_and(|positions| positions.inventory_cut.is_some());
            let histories = spec.history_streams.iter().all(|stream| {
                self.history_revisions
                    .get(&(origin.to_owned(), account.to_owned(), stream.clone()))
                    .is_some_and(|revisions| !revisions.is_empty())
            });
            let executions = self.designated_account(origin, account).is_none()
                || self.execution_delivery(origin, account).is_some();
            inventory && histories && executions
        })
    }

    /// Retire `key`: its declaration and code leave the state, and it is retired. Its outcome and
    /// the digests of what declared it stay.
    fn retire_listing(&mut self, key: &Key) {
        if !self.retirement.retired.insert(key.clone()) {
            return;
        }
        if let Some(stored) = self.listings.remove(key) {
            self.bindings.listing_changed(key);
            self.funding_index.listing_changed(&key.1);
            self.depth_events.listing(self.retirement.swept, key.clone());
            self.listing_codes.remove(&(stored.agreement.code, stored.agreement.registry));
        }
        self.retirement.retired_since_kept += 1;
    }
}

#[cfg(test)]
mod tests {
    use exact::name::{Agreement, Asset, Quantity, Scoped, Source};
    use exact::num::{PosQ, Q};
    use exact::schema::{BookExtent, BookLevel, Param, ParamValue};
    use exact::text::Text;
    use exact::unit::{Denominator, Dimension, UnitSpec};

    use crate::event::{scoped_key, Event, LifecycleKind, Stamp, StatedValue};
    use crate::Folded;

    fn stamp(ns: u64) -> Stamp {
        Stamp { wall_ns: ns, monotonic_ns: ns }
    }

    fn kalshi(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
    }

    fn declared(listing: &Agreement) -> Event {
        Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
            params: Vec::new(),
            legs: Vec::new(),
        }
    }

    fn determined(listing: &Agreement, preliminary: bool) -> Event {
        settled_at(listing, preliminary, Q::one(), None)
    }

    fn settled_at(listing: &Agreement, preliminary: bool, value: Q, stated_underlying: Option<StatedValue>) -> Event {
        Event::Determination {
            listing: listing.clone(),
            value,
            unit: UnitSpec::of(
                Dimension::Asset { asset: Asset::of(Scoped::of(b"asset", b"USD")) },
                Denominator::One,
                PosQ::one(),
            ),
            basis: None,
            label: "yes".to_owned(),
            preliminary,
            stated_underlying,
        }
    }

    fn lifecycle(listing: &Agreement, kind: LifecycleKind) -> Event {
        Event::LifecycleSignal {
            origin: "kalshi".to_owned(),
            target: listing.clone(),
            kind,
            detail: String::new(),
            effective_at: None,
        }
    }

    fn census(state: &Folded, name: &str) -> u64 {
        match state.census().into_iter().find(|(field, _)| *field == name) {
            Some((_, count)) => count,
            None => panic!("the census has no {name}"),
        }
    }

    #[test]
    fn an_ended_listing_retires_at_the_next_receipt_and_its_outcome_stays() {
        let (a, b, c, d) = (kalshi("KXA-1"), kalshi("KXB-1"), kalshi("KXC-1"), kalshi("KXD-1"));
        let mut state = Folded::default();
        for (cut, listing) in [(1, &a), (2, &b), (3, &c)] {
            state.apply(cut, stamp(cut), &declared(listing));
        }
        // At the receipt that ended it, every reader of its step still finds it, determined.
        state.apply(4, stamp(4), &determined(&a, false));
        assert!(state.listing(&a).is_some() && state.payout_fix(&a).is_some() && !state.is_retired(&a));
        // A preliminary determination and a close end nothing.
        state.apply(5, stamp(5), &determined(&b, true));
        state.apply(6, stamp(6), &lifecycle(&c, LifecycleKind::Closed));
        assert!(state.is_retired(&a) && state.listing(&a).is_none() && state.payout_fix(&a).is_some());
        assert!(state.listing(&b).is_some() && state.payout_fix(&b).is_some() && !state.is_retired(&b));
        assert!(state.listing(&c).is_some() && !state.is_retired(&c));
        // Declared again, as a crawl of settled events does: the declaration stays out, and its
        // digest is told, so capture records no page restating it again.
        state.apply(7, stamp(7), &declared(&a));
        let Some((entity, digest)) = declared(&a).declares() else { panic!("a declaration declares") };
        assert!(state.listing(&a).is_none() && state.last_declared(&entity) == Some(&digest));
        // The venue's later statement of the value it settled on refines the outcome, as Kalshi's
        // market record does after its lifecycle stream's settle.
        let stated = StatedValue { text: "1934.19".to_owned(), value: None };
        state.apply(8, stamp(8), &settled_at(&a, false, Q::one(), Some(stated.clone())));
        let fix = state.payout_fix(&a).expect("a retired listing's determination");
        assert!(fix.stated_underlying == Some(stated) && !fix.disputed && !fix.preliminary);
        // A conflicting final marks it disputed; a lifecycle signal restating it adds nothing.
        let signals = state.lifecycle_signals().get(&scoped_key(a.id())).map(Vec::len);
        state.apply(9, stamp(9), &settled_at(&a, false, Q::zero(), None));
        state.apply(10, stamp(10), &lifecycle(&a, LifecycleKind::Finalized));
        assert!(state.payout_fix(&a).is_some_and(|fix| fix.disputed));
        assert!(state.lifecycle_signals().get(&scoped_key(a.id())).map(Vec::len) == signals);
        state.apply(11, stamp(11), &declared(&d));
        assert!(state.listing(&a).is_none() && state.is_retired(&a));
        // A finalized lifecycle ends a listing as a final determination does.
        state.apply(12, stamp(12), &lifecycle(&c, LifecycleKind::Finalized));
        state.apply(13, stamp(13), &declared(&d));
        assert!(state.is_retired(&c) && state.listing(&c).is_none());
        assert!(state.lifecycle_signals().contains_key(&scoped_key(c.id())), "the retired listing's lifecycle went");
        assert!(state.listing(&d).is_some() && state.listing(&b).is_some());
        assert_eq!((census(&state, "listings"), census(&state, "retired_listings")), (2, 2));
        assert_eq!(census(&state, "payout_fixes"), 2, "a retired listing's determination went");
    }

    #[test]
    fn a_retired_listings_cell_holds_no_book_and_a_late_frame_does_not_fill_it() {
        let (a, b) = (kalshi("KXA-1"), kalshi("KXB-1"));
        let book = |listing: &Agreement| Event::BookSnapshot {
            origin: "kalshi".to_owned(),
            stream_id: 7,
            listing: listing.clone(),
            extent: BookExtent::Full,
            bids: vec![BookLevel { price: Q::one(), qty: Q::one() }],
            asks: Vec::new(),
            sequence: None,
        };
        let mut state = Folded::default();
        state.apply(1, stamp(1), &declared(&a));
        state.apply(2, stamp(2), &declared(&b));
        state.apply(3, stamp(3), &book(&a));
        state.apply(4, stamp(4), &book(&b));
        assert!(state.market.book("kalshi", &a).is_some() && state.market.socket_count() == 2);
        state.apply(5, stamp(5), &determined(&a, false));
        assert!(state.market.book("kalshi", &a).is_some(), "the book went before the step that ended it was read");
        state.apply(6, stamp(6), &declared(&kalshi("KXC-1")));
        assert!(state.is_retired(&a) && state.market.book("kalshi", &a).is_none());
        assert_eq!(state.market.socket_count(), 1, "the retired listing's socket stayed");
        // A book frame for it after it retired, as a resubscription sends: nothing changes.
        state.apply(7, stamp(7), &book(&a));
        assert!(state.market.book("kalshi", &a).is_none() && state.market.book("kalshi", &b).is_some());
    }

    #[test]
    fn the_names_a_retired_listing_alone_held_go_and_every_live_listing_reads_the_same() {
        // Each listing states rules of its own: a passage no other listing holds.
        let ruled = |listing: &Agreement, text: &str| Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: Source::of(Scoped::of(b"source", b"kalshi_markets")),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"rules")),
                value: ParamValue::Inline {
                    source: Source::of(Scoped::of(b"source", b"kalshi_rules")),
                    text: Text::from_bytes(text.as_bytes()),
                },
            }],
            legs: Vec::new(),
        };
        let listings: Vec<Agreement> = (0..8).map(|n| kalshi(&format!("KXR-{n}"))).collect();
        let mut state = Folded::default();
        let mut cut = 0;
        for (n, listing) in listings.iter().enumerate() {
            cut += 1;
            state.apply(cut, stamp(cut), &ruled(listing, &format!("the rules of market {n}, in full")));
        }
        let kept = &listings[4..];
        let before: Vec<Vec<Param>> = kept.iter().map(|listing| state.listing(listing).expect("declared").params).collect();
        let names_before = census(&state, "names");
        for listing in &listings[..4] {
            cut += 1;
            state.apply(cut, stamp(cut), &determined(listing, false));
        }
        cut += 1;
        state.apply(cut, stamp(cut), &declared(&kalshi("KXR-9")));
        assert_eq!(census(&state, "retired_listings"), 4);
        // The four retired listings' codes and rules went; the new listing's code came.
        assert!(census(&state, "names") + 8 - 1 <= names_before, "{} names, from {names_before}", census(&state, "names"));
        let after: Vec<Vec<Param>> = kept.iter().map(|listing| state.listing(listing).expect("live").params).collect();
        assert!(after == before, "a live listing reads otherwise after the names were compacted");
        for listing in kept {
            let code = String::from_utf8(listing.id().code().to_vec()).expect("a code");
            assert!(
                state.resolved_listing_by_code("kalshi", &code).is_some_and(|found| found.agreement == *listing),
                "{code} is not found by its code after the names were compacted"
            );
        }
    }

    #[test]
    fn a_listing_a_record_of_ours_names_never_retires() {
        let (held, other) = (kalshi("KXH-1"), kalshi("KXO-1"));
        let mut state = Folded::default();
        state.apply(1, stamp(1), &declared(&held));
        state.apply(2, stamp(2), &declared(&other));
        // Our account's position in it, flat: the settlement's posting may still need its terms.
        state.apply(
            3,
            stamp(3),
            &Event::PositionAttested {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: None,
                listing: held.clone(),
                qty: Q::zero(),
                basis: crate::PositionBasis::default(),
                realized_pnl: None,
                unrealized_pnl: None,
            },
        );
        state.apply(4, stamp(4), &determined(&held, false));
        state.apply(5, stamp(5), &determined(&other, false));
        state.apply(6, stamp(6), &lifecycle(&other, LifecycleKind::Closed));
        assert!(state.is_pinned(&held) && !state.is_retired(&held));
        assert!(state.market.is_retired(&held), "an ended listing's cell stayed because a record of ours names it");
        assert!(state.listing(&held).is_some() && state.payout_fix(&held).is_some());
        assert!(state.is_retired(&other) && state.listing(&other).is_none(), "the listing no record of ours names stayed");
    }

    #[test]
    fn an_origin_in_custody_retires_nothing_before_its_accounts_have_stated_their_histories() {
        let ours = kalshi("KXW-1");
        let public = Agreement::of(Scoped::of(b"okx instrument", b"BTC-USD"));
        let mut state = Folded::default();
        state.apply(1, stamp(1), &Event::WordStated { acting: vec!["kalshi".to_owned()] });
        state.apply(2, stamp(2), &declared(&ours));
        state.apply(3, stamp(3), &declared(&public));
        state.apply(4, stamp(4), &determined(&ours, false));
        state.apply(5, stamp(5), &determined(&public, false));
        state.apply(6, stamp(6), &declared(&kalshi("KXX-1")));
        // An origin in custody whose accounts have stated nothing: our history may yet name it.
        assert!(!state.is_retired(&ours) && state.listing(&ours).is_some() && state.payout_fix(&ours).is_some());
        assert_eq!(census(&state, "ended_listings_waiting"), 1);
        assert!(state.market.is_retired(&ours), "the market waited on the ledger's history to retire a cell");
        // An origin not in custody has no history of ours.
        assert!(state.is_retired(&public) && state.listing(&public).is_none());
    }
}
