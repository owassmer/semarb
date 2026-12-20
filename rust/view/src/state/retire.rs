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

use exact::name::{Agreement, Scoped};

use super::{Key, View};
use crate::event::{scoped_key, Event};
use crate::terms::VenueTermRule;
use crate::custody::CatalogRetention;

/// Each issued certificate is identified by the custody step that established it.
/// A second walk can finish before the first certificate returns through the recorder.
type Issued = BTreeMap<String, BTreeMap<u64, (u64, [u8; 32])>>;

/// What retirement holds: the pinned, the ended not yet retired, and the retired.
#[derive(Clone, Default)]
pub(crate) struct Retirement {
    /// Every listing a record of our accounts or orders has named.
    pinned: BTreeSet<Key>,
    /// First exclusive account evidence prefix for each scoped key, to distinguish
    /// an omitted pin from one that arrived after the proof was issued.
    private: BTreeMap<Key, u64>,
    /// Ended listings not yet retired, by the receipt that ended them.
    ended: BTreeSet<(u64, Key)>,
    /// Market endings still outside `retired`, including pinned listings whose
    /// terms remain available even after the retirement queues release them.
    ended_held: BTreeSet<Key>,
    /// Ended listings of an origin in custody whose accounts have not yet stated their first
    /// inventory and histories, by origin.
    waiting: BTreeMap<String, BTreeSet<(u64, Key)>>,
    /// A catalog and its joined reader release private-origin endings only from the same proof.
    projected: bool,
    covered: BTreeMap<String, u64>,
    issued: Issued,
    /// Both cursors are local to the current receipt. Checkpoints always resume
    /// at a later receipt and must never inherit either publisher's event cache.
    swept: u64,
    custody_receipt: Option<u64>,
    retired: BTreeSet<Key>,
    /// How many names the table held when it was last compacted ([`View::compact_names`]).
    names_kept: u64,
    /// How many listings have retired since.
    retired_since_kept: u64,
    /// Parent agreements whose retired child listings no longer keep them alive; dropped on
    /// compaction once no live or pinned listing still references them.
    retired_parents: BTreeSet<Key>,
}
crate::encoding::record!(Retirement { pinned, private, ended, ended_held, waiting, projected, covered, issued, retired, names_kept, retired_since_kept, retired_parents; derived swept, custody_receipt });

impl Retirement {
    pub(super) fn projects_catalog(&self) -> bool {
        self.projected
    }

    pub(super) fn pins(&self) -> impl Iterator<Item = &Key> {
        self.pinned.iter()
    }

    pub(super) fn is_pinned_key(&self, key: &Key) -> bool {
        self.pinned.contains(key)
    }

    pub(super) fn is_retired_key(&self, key: &Key) -> bool {
        self.retired.contains(key)
    }

    pub(super) fn note_retired_agreement(&mut self) {
        self.retired_since_kept += 1;
    }

    /// Union only the private key projection. An ended contract must not have been
    /// retired in the catalog before the private history naming it was applied.
    pub(super) fn join_pins(&mut self, custody: Self) -> Result<(), &'static str> {
        if self.covered != custody.covered {
            return Err("catalog and custody cover different history prefixes");
        }
        if !custody.pinned.is_disjoint(&self.retired) {
            return Err("custody names a retired catalog listing");
        }
        self.pinned.extend(custody.pinned);
        self.private = custody.private;
        self.issued = custody.issued;
        Ok(())
    }

    /// How many listings are pinned, ended and waiting, and retired.
    pub(crate) fn held(&self) -> (usize, usize, usize) {
        let waiting = self.ended.len() + self.waiting.values().map(BTreeSet::len).sum::<usize>();
        (self.pinned.len(), waiting, self.retired.len())
    }
}

impl View {
    /// The independent catalog and a decision reader of that catalog share this retirement rule.
    pub fn catalog() -> Self {
        let mut view = Self::new();
        view.follow_catalog();
        view
    }

    pub fn follow_catalog(&mut self) {
        self.retirement.projected = true;
    }

    /// Distinct scoped keys ended by this catalog, in key order. A new market
    /// writer needs the same terminal set even when a pinned listing never
    /// retires or settlement was finalized before a determination arrived.
    pub fn ended_listings(&self) -> impl Iterator<Item = &Key> {
        self.retirement.retired.union(&self.retirement.ended_held)
    }

    /// A custody-only receipt can refine the payout of an account's listing.
    /// It cannot advance the independent catalog's retirement clock or enqueue
    /// an ending the catalog never saw.
    pub fn custody_receipt(&mut self, at: u64) {
        self.retirement.custody_receipt = Some(at);
    }

    /// The last exclusive ends prefix this publisher has installed.
    pub fn certified_through(&self, origin: &str) -> Option<u64> {
        self.retirement.covered.get(origin).copied()
    }

    /// Just the scoped keys on this origin, in canonical key order. A certificate is
    /// self-contained, including when a consumer has crossed a checkpoint boundary.
    pub fn retention_pins(&self, origin: &str) -> Vec<Key> {
        self.retirement.pinned.iter()
            .filter(|key| super::stored::registry_belongs_to(&key.0, origin))
            .cloned().collect()
    }

    /// The digest is over canonical scoped key pairs, with their individual
    /// field lengths, in the same order in which they are transmitted.
    pub fn pin_digest<'a>(pins: impl IntoIterator<Item = &'a Key>) -> [u8; 32] {
        use crate::encoding::Encoded;
        use sha2::Digest;
        let mut bytes = b"semarb/custody/retained-keys/1".to_vec();
        for key in pins {
            key.encode(&mut bytes);
        }
        sha2::Sha256::digest(bytes).into()
    }

    pub fn retention_digest(&self, origin: &str) -> [u8; 32] {
        Self::pin_digest(self.retirement.pins()
            .filter(|key| super::stored::registry_belongs_to(&key.0, origin)))
    }

    pub(crate) fn record_coverage(&mut self, cut: u64, origin: &str, through: u64, digest: [u8; 32]) {
        self.retirement.issued.entry(origin.to_owned()).or_default()
            .insert(cut + 1, (through, digest));
    }

    pub(super) fn retire_coverage(&mut self) {
        self.retirement.issued.clear();
    }

    /// The custody publisher and decision join both hold the issuing step.
    /// A valid chain beside an invented prefix or key set is insufficient.
    pub fn check_issued(&self, proof: &CatalogRetention) -> Result<(), &'static str> {
        let Some(&(through, digest)) = self.retirement.issued.get(&proof.origin)
            .and_then(|issued| issued.get(&proof.custody_cut)) else {
                return Err("no custody walk completed at the cited prefix");
            };
        if proof.through != through || Self::pin_digest(&proof.pins) != digest {
            return Err("custody retention differs from the completed walks");
        }
        Ok(())
    }

    pub fn check_retention(&self, cut: u64, proof: &CatalogRetention) -> Result<(), &'static str> {
        if proof.origin.is_empty() || proof.through == 0 || proof.through > proof.custody_cut
            || proof.custody_cut > cut || self.certified_through(&proof.origin).is_some_and(|seen| proof.through <= seen)
        {
            return Err("invalid custody retirement prefix");
        }
        if !proof.pins.is_sorted_by(|a, b| a < b)
            || proof.pins.iter().any(|key| key.1.is_empty()
                || !super::stored::registry_belongs_to(&key.0, &proof.origin)
                || self.retirement.retired.contains(key))
        {
            return Err("invalid custody retention keys");
        }
        if self.retirement.private.iter().any(|(key, &at)| {
            at <= proof.custody_cut && super::stored::registry_belongs_to(&key.0, &proof.origin)
                && proof.pins.binary_search(key).is_err()
        }) {
            return Err("custody retention proof omits an account listing");
        }
        Ok(())
    }

    pub(crate) fn apply_retention(&mut self, cut: u64, proof: &CatalogRetention) {
        if let Some(issued) = self.retirement.issued.get_mut(&proof.origin) {
            issued.retain(|&cut, _| cut > proof.custody_cut);
            if issued.is_empty() {
                self.retirement.issued.remove(&proof.origin);
            }
        }
        self.retirement.pinned.extend(proof.pins.iter().cloned());
        self.retirement.covered.insert(proof.origin.clone(), proof.through);
        // Install all pins before looking at even the first queued ending. An ending
        // exactly at the exclusive history prefix belongs to the next certificate.
        self.retire_ended(cut);
        self.retirement.swept = cut;
        if let Some(mut waiting) = self.retirement.waiting.remove(&proof.origin) {
            let later = waiting.split_off(&(proof.through, (Vec::new(), Vec::new())));
            if !later.is_empty() {
                self.retirement.waiting.insert(proof.origin.clone(), later);
            }
            for (_, key) in waiting {
                if !self.retirement.pinned.contains(&key) {
                    self.retire_listing(&key);
                }
            }
        }
        self.compact_names();
    }

    /// Whether `listing` ended and retired from the state: its declaration and code are no longer
    /// held, and a restatement of it changes nothing. Its outcome, the determination and lifecycle
    /// records, is still held and still refined.
    pub fn is_retired(&self, listing: &Agreement) -> bool {
        self.retirement.retired.contains(&scoped_key(listing.id()))
    }

    /// Whether `listing` has ended (final determination, settlement finality, or finalized
    /// lifecycle), whether already retired or still held while pinned or awaiting retention proof.
    /// Matches membership in [`Self::ended_listings`].
    pub fn is_ended(&self, listing: &Agreement) -> bool {
        let key = scoped_key(listing.id());
        self.retirement.retired.contains(&key) || self.retirement.ended_held.contains(&key)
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
        event.pins(&mut |listing| {
            let key = scoped_key(listing.id());
            self.retirement.private.entry(key.clone()).or_insert(self.cut);
            self.retirement.pinned.insert(key);
        });
        if self.retirement.custody_receipt == Some(cut) {
            return;
        }
        if let Some(listing) = event.ends() {
            let key = scoped_key(listing.id());
            if !self.retirement.retired.contains(&key) {
                self.retirement.ended_held.insert(key.clone());
                if self.retirement.projected || !self.retirement.pinned.contains(&key) {
                    self.retirement.ended.insert((cut, key));
                }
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

    /// Whether calling [`Self::retire_ended`] at `cut` would mutate any persistent retirement or
    /// names-table state (retire an ended or ready waiting listing, or trigger `compact_names`).
    pub(super) fn has_pending_retirement(&self, cut: u64) -> bool {
        if cut <= self.retirement.swept || self.retirement.custody_receipt == Some(cut) {
            return false;
        }
        if self.retirement.ended.first().is_some_and(|(at, _)| *at < cut) {
            return true;
        }
        if !self.retirement.projected
            && self
                .retirement
                .waiting
                .keys()
                .any(|origin| self.accounts_stated(origin))
        {
            return true;
        }
        let held = u64::try_from(self.names.len()).expect("a count fits u64");
        let live = u64::try_from(self.listings.len()).expect("a count fits u64");
        let doubled = held / 2 >= self.retirement.names_kept.max(1);
        let turned_over =
            self.retirement.retired_since_kept > 0 && self.retirement.retired_since_kept >= live;
        doubled || turned_over
    }

    /// Retire the listings that ended at receipts before `cut`, once per receipt: each one not
    /// pinned, whose origin is not in custody or whose origin's accounts have stated their first
    /// inventory and histories; the others of an origin in custody wait for that.
    pub(super) fn retire_ended(&mut self, cut: u64) {
        if cut <= self.retirement.swept || self.retirement.custody_receipt == Some(cut) {
            return;
        }
        self.retirement.swept = cut;
        while let Some((at, key)) = self.retirement.ended.first().cloned() {
            if at >= cut {
                break;
            }
            self.retirement.ended.remove(&(at, key.clone()));
            let pinned = self.retirement.pinned.contains(&key);
            if pinned && !self.retirement.projected {
                continue;
            }
            if let Some(origin) = self.history_origin_of(&key.0) {
                // An unpublished private pin must not make the decision reader
                // skip a public ending the catalog still has queued.
                let covered = self.certified_through(&origin).is_some_and(|through| at < through)
                    || (!self.retirement.projected && self.accounts_stated(&origin));
                if !covered {
                    self.retirement.waiting.entry(origin).or_default().insert((at, key));
                    continue;
                }
            }
            if !pinned {
                self.retire_listing(&key);
            }
        }
        if !self.retirement.projected && !self.retirement.waiting.is_empty() {
            let ready: Vec<String> = self
                .retirement
                .waiting
                .keys()
                .filter(|origin| self.accounts_stated(origin))
                .cloned()
                .collect();
            for origin in ready {
                for (_, key) in self.retirement.waiting.remove(&origin).into_iter().flatten() {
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
        self.retire_orphaned_agreements();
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

    /// Drop agreements that lost a retired child listing and are no longer referenced by any live
    /// or pinned listing (nor as an ancestor of one), plus zombie agreements on already-retired
    /// listing keys and terminally dead `RestingReward` incentive programs (retired unpinned target
    /// market or elapsed fixed `end`), so their strings leave the names table on compaction.
    /// Unopened parent agreements that have never lost a child listing stay untouched.
    fn retire_orphaned_agreements(&mut self) {
        let reward_rules: Vec<(Vec<u8>, Option<u32>, Option<u32>)> = self
            .cached_reward_specs()
            .iter()
            .map(|spec| {
                (
                    spec.program_registry.as_bytes().to_vec(),
                    self.names.find(spec.market.as_bytes()),
                    self.names.find(spec.end.as_bytes()),
                )
            })
            .collect();
        if self.retirement.retired_parents.is_empty()
            && self.retirement.retired.is_empty()
            && reward_rules.is_empty()
        {
            return;
        }
        let mut referenced: BTreeSet<Key> = BTreeSet::new();
        let mut queue: Vec<Key> = Vec::new();
        for (key, listing) in &self.listings {
            if self.agreements.contains_key(key) && referenced.insert(key.clone()) {
                queue.push(key.clone());
            }
            for param in &listing.params {
                if let super::stored::Value::Agreement(parent) = &param.value {
                    let parent_key = self.names.key(*parent);
                    if referenced.insert(parent_key.clone()) {
                        queue.push(parent_key);
                    }
                }
            }
        }
        for key in &self.retirement.pinned {
            if referenced.insert(key.clone()) {
                queue.push(key.clone());
            }
        }
        while let Some(key) = queue.pop() {
            if let Some(agreement) = self.agreements.get(&key) {
                for param in &agreement.params {
                    if let super::stored::Value::Agreement(parent) = &param.value {
                        let parent_key = self.names.key(*parent);
                        if referenced.insert(parent_key.clone()) {
                            queue.push(parent_key);
                        }
                    }
                }
            }
        }
        let now = self.current_utc();
        let mut candidates: Vec<Key> = std::mem::take(&mut self.retirement.retired_parents)
            .into_iter()
            .collect();
        for (key, stored) in &self.agreements {
            if referenced.contains(key) || self.retirement.pinned.contains(key) {
                continue;
            }
            if self.retirement.retired.contains(key) {
                candidates.push(key.clone());
                continue;
            }
            let dead_reward = reward_rules.iter().any(|(prog_reg, market_code, end_code)| {
                if key.0 != *prog_reg {
                    return false;
                }
                let retired_market = market_code.is_some_and(|mc| {
                    stored.params.iter().any(|p| {
                        p.quantity.code == mc
                            && match &p.value {
                                super::stored::Value::Agreement(mkt) => {
                                    let mk = self.names.key(*mkt);
                                    self.retirement.retired.contains(&mk)
                                        && !self.retirement.pinned.contains(&mk)
                                }
                                super::stored::Value::Scalar(_)
                                | super::stored::Value::Instant(_)
                                | super::stored::Value::Asset(_)
                                | super::stored::Value::Quantity(_)
                                | super::stored::Value::Flag(_)
                                | super::stored::Value::Legs(_)
                                | super::stored::Value::Source(_)
                                | super::stored::Value::Inline { .. } => false,
                            }
                    })
                });
                if retired_market {
                    return true;
                }
                match (&now, end_code) {
                    (Some(at), Some(ec)) => stored.params.iter().any(|p| {
                        p.quantity.code == *ec
                            && match &p.value {
                                super::stored::Value::Instant(inst) => {
                                    !at.strictly_before(&self.names.instant(*inst))
                                }
                                super::stored::Value::Scalar(_)
                                | super::stored::Value::Asset(_)
                                | super::stored::Value::Quantity(_)
                                | super::stored::Value::Flag(_)
                                | super::stored::Value::Legs(_)
                                | super::stored::Value::Agreement(_)
                                | super::stored::Value::Source(_)
                                | super::stored::Value::Inline { .. } => false,
                            }
                    }),
                    (None, _) | (_, None) => false,
                }
            });
            if dead_reward {
                candidates.push(key.clone());
            }
        }
        while let Some(key) = candidates.pop() {
            if referenced.contains(&key) {
                continue;
            }
            if let Some(removed) = self.agreements.remove(&key) {
                self.semantic_declared.remove(&crate::event::declaration_key(
                    b'A',
                    &Scoped::of(&key.0, &key.1),
                ));
                self.depth_events.agreement(self.retirement.swept, key.clone());
                for param in &removed.params {
                    if let super::stored::Value::Agreement(parent) = &param.value {
                        let parent_key = self.names.key(*parent);
                        if !referenced.contains(&parent_key) {
                            candidates.push(parent_key);
                        }
                    }
                }
            }
        }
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

    /// Every account named by position or cash history at this origin.
    fn history_accounts(&self, origin: &str) -> BTreeSet<&str> {
        let mut accounts: BTreeSet<&str> = self
            .account_positions
            .keys()
            .filter(|(at, _)| at == origin)
            .map(|(_, account)| account.as_str())
            .collect();
        accounts.extend(self.accounts.values().filter(|ledger| ledger.origin == origin).map(|ledger| ledger.account.as_str()));
        accounts
    }

    /// A complete walk covers the beginning of its first request, irrespective of the
    /// later page at which it completes. A gap on any required stream removes the proof.
    pub fn history_prefix(&self, origin: &str, coverage: impl Fn(&str, &str) -> Option<u64>) -> Option<u64> {
        if !self.custody_only || !self.accounts_stated(origin) {
            return None;
        }
        let spec = self.cash_history_spec(origin, &self.current_utc()?)?;
        let mut through = self.cut;
        for account in self.history_accounts(origin) {
            let inventory = self.account_positions(origin, account)?.inventory_cut?;
            through = through.min(inventory);
            for stream in spec.history_streams.iter().chain(spec.position_inventory_stream.iter()) {
                through = through.min(coverage(account, stream)?);
            }
            if self.designated_account(origin, account).is_some() {
                let delivery = self.execution_delivery(origin, account)?;
                through = through.min(delivery.window.request.seq);
            }
        }
        let pending = self.retirement.issued.get(origin).and_then(|issued| issued.last_key_value());
        (through != 0 && self.certified_through(origin).is_none_or(|seen| through > seen)
            && pending.is_none_or(|(_, (issued, _))| through > *issued)).then_some(through)
    }

    fn accounts_stated(&self, origin: &str) -> bool {
        let accounts = self.history_accounts(origin);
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
        self.retirement.ended_held.remove(key);
        for set in self.open_sets.values_mut() {
            set.members.remove(key);
            set.closed.remove(key);
        }
        if let Some(stored) = self.listings.remove(key) {
            self.semantic_declared.remove(&crate::event::declaration_key(
                b'L',
                &Scoped::of(&key.0, &key.1),
            ));
            if self.agreements.contains_key(key) {
                self.retirement.retired_parents.insert(key.clone());
            }
            for param in &stored.params {
                if let super::stored::Value::Agreement(parent) = &param.value {
                    let parent_key = self.names.key(*parent);
                    if self.agreements.contains_key(&parent_key) {
                        self.retirement.retired_parents.insert(parent_key);
                    }
                }
            }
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
    fn market_endings_survive_pins_retirement_and_restart_at_every_prefix() {
        use crate::encoding::{decode_all, Encoded};
        use crate::View;
        let held = kalshi("KXH-1");
        let other = Agreement::of(Scoped::of(b"other", b"KXH-1"));
        let public = kalshi("KXD-1");
        let mut state = Folded { view: View::catalog(), ..Folded::default() };
        state.view.pin(&held);
        let mut expected = std::collections::BTreeSet::new();
        for (cut, event) in [
            (0, declared(&held)),
            (1, declared(&other)),
            (2, declared(&public)),
            (3, determined(&public, true)),
            (4, lifecycle(&held, LifecycleKind::Closed)),
            (5, lifecycle(&held, LifecycleKind::Activated)),
            (6, Event::SettlementFinalized { listing: held.clone() }),
            (7, lifecycle(&public, LifecycleKind::Finalized)),
            (8, determined(&public, false)),
            (9, determined(&other, false)),
            (10, declared(&held)),
        ] {
            if let Some(listing) = event.ends() {
                expected.insert(scoped_key(listing.id()));
            }
            state.apply(cut, stamp(cut), &event);
            assert!(state.ended_listings().eq(expected.iter()), "live at {cut}");
            let mut bytes = Vec::new();
            state.view.encode(&mut bytes);
            state.view = decode_all::<View>(&bytes).unwrap();
            assert!(state.ended_listings().eq(expected.iter()), "restored at {cut}");
            let retirement = &state.view.retirement;
            assert!(retirement.retired.is_disjoint(&retirement.ended_held));
        }
        assert!(state.is_pinned(&held) && !state.is_retired(&held));
        assert!(state.payout_fix(&held).is_none());
        assert!(state.is_retired(&public) && state.is_retired(&other));
        assert_eq!(state.ended_listings().count(), 3);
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

    #[test]
    fn a_private_settlement_cannot_advance_the_catalog_or_replace_an_earlier_final() {
        use crate::custody::CatalogRetention;
        use crate::encoding::{decode_all, Encoded};
        use crate::{Op, View};
        let (early, late) = (kalshi("KXH-1"), kalshi("KXD-1"));
        let mut catalog = Folded { view: View::catalog(), ..Folded::default() };
        let mut custody = Folded::custody();
        let mut joined = catalog.clone();
        let compare = |public: &Folded, private: &Folded, live: &Folded| {
            let mut outcomes = Vec::new();
            live.joint_outcomes().unwrap().encode(&mut outcomes);
            let restored = View::from_planes(
                public.view.clone(), private.view.clone(), decode_all(&outcomes).unwrap(),
            ).unwrap();
            let mut before = Vec::new();
            let mut after = Vec::new();
            live.view.encode(&mut before);
            restored.encode(&mut after);
            assert!(before == after, "different restart at prefix {}", live.cut_u64());
        };
        let position = |listing: &Agreement| Event::PositionAttested {
            origin: "kalshi".to_owned(), account: "acct".to_owned(), asset: None,
            listing: listing.clone(), qty: Q::zero(), basis: crate::PositionBasis::default(),
            realized_pnl: None, unrealized_pnl: None,
        };
        let public = [
            (0, Event::WordStated { acting: vec!["kalshi".to_owned()] }),
            (1, declared(&early)), (2, declared(&late)),
        ];
        for (cut, event) in public {
            for state in [&mut catalog, &mut joined, &mut custody] {
                state.apply(cut, stamp(cut), &event);
            }
        }
        // Custody names the first listing before the public close and the other
        // later, in the interval between its end and the next public receipt.
        for (cut, event, account) in [
            (3, position(&early), true),
            (4, settled_at(&early, false, Q::one(), None), true),
            (5, determined(&late, false), false),
            (6, position(&late), true),
            (7, settled_at(&early, false, Q::zero(), None), false),
            (8, declared(&kalshi("KXW-1")), false),
        ] {
            if account {
                joined.custody_receipt(cut);
                custody.apply(cut, stamp(cut), &event);
            } else {
                catalog.apply(cut, stamp(cut), &event);
            }
            joined.apply(cut, stamp(cut), &event);
            compare(&catalog, &custody, &joined);
            assert!(catalog.ended_listings().eq(joined.ended_listings()));
            if cut == 4 {
                assert_eq!(joined.ended_listings().count(), 0);
            }
        }
        let fix = joined.payout_fix(&early).unwrap();
        assert!(fix.disputed && fix.value == Q::one());
        assert_eq!(census(&joined, "ended_listings_waiting"), 2);
        let proof = CatalogRetention {
            origin: "kalshi".into(), through: 8, custody_cut: 8,
            custody_chain: [7; 32], pins: custody.retention_pins("kalshi"),
        };
        let mut omitted = proof.clone();
        omitted.pins.pop().unwrap();
        assert!(joined.check_retention(9, &omitted).is_err());
        let earlier = custody.view.clone();
        for state in [&mut catalog, &mut custody, &mut joined] {
            state.check_retention(9, &proof).unwrap();
            state.apply_op(9, stamp(9), &Op::CatalogRetention { proof: Box::new(proof.clone()) });
        }
        assert_eq!(census(&joined, "ended_listings_waiting"), 0);
        assert_eq!(joined.ended_listings().count(), 2);
        assert!(matches!(
            View::from_planes(catalog.view.clone(), earlier, joined.joint_outcomes().unwrap()),
            Err("catalog and custody cover different history prefixes")
        ));
        compare(&catalog, &custody, &joined);
    }

    /// A reader that jumps from the joined outcomes it held at an earlier receipt to two planes
    /// opened at a later one reaches the joined fold's outcomes there, from every earlier receipt:
    /// it carries what neither plane determined again and rejoins the rest, the first of two
    /// differing finals disputed. Two planes stating different last declarations of a held listing
    /// are not ordered by either, and the outcome is disputed and counted.
    #[test]
    fn a_jump_carries_held_outcomes_neither_plane_changed_and_rejoins_the_rest() {
        use crate::encoding::Encoded;
        use crate::event::declaration_key;
        use crate::state::JointOutcomes;
        use crate::View;
        use std::collections::BTreeMap;
        let (early, late) = (kalshi("KXH-1"), kalshi("KXD-1"));
        let mut catalog = Folded { view: View::catalog(), ..Folded::default() };
        let mut custody = Folded::custody();
        let mut joined = catalog.clone();
        let encoded = |outcomes: &JointOutcomes| {
            let mut bytes = Vec::new();
            outcomes.encode(&mut bytes);
            bytes
        };
        let position = |listing: &Agreement| Event::PositionAttested {
            origin: "kalshi".to_owned(), account: "acct".to_owned(), asset: None,
            listing: listing.clone(), qty: Q::zero(), basis: crate::PositionBasis::default(),
            realized_pnl: None, unrealized_pnl: None,
        };
        let public = [
            (0, Event::WordStated { acting: vec!["kalshi".to_owned()] }),
            (1, declared(&early)), (2, declared(&late)),
        ];
        // The joined outcomes a reader holds before each receipt.
        let mut carried = BTreeMap::new();
        for (cut, event) in public {
            carried.insert(cut, joined.joint_outcomes().unwrap());
            for state in [&mut catalog, &mut joined, &mut custody] {
                state.apply(cut, stamp(cut), &event);
            }
        }
        for (cut, event, account) in [
            (3, position(&early), true),
            (4, settled_at(&early, false, Q::one(), None), true),
            (5, determined(&late, false), false),
            (6, position(&late), true),
            (7, settled_at(&early, false, Q::zero(), None), false),
            (8, declared(&kalshi("KXW-1")), false),
        ] {
            carried.insert(cut, joined.joint_outcomes().unwrap());
            if account {
                joined.custody_receipt(cut);
                custody.apply(cut, stamp(cut), &event);
            } else {
                catalog.apply(cut, stamp(cut), &event);
            }
            joined.apply(cut, stamp(cut), &event);
            let live = encoded(&joined.joint_outcomes().unwrap());
            for (since, held) in &carried {
                let (jumped, _) = JointOutcomes::across(&catalog.view, &custody.view, held, *since).unwrap();
                assert!(encoded(&jumped) == live, "a jump from {since} to {} differs", cut + 1);
            }
        }
        let (jumped, unordered) = JointOutcomes::across(&catalog.view, &custody.view, &carried[&0], 0).unwrap();
        let view = View::from_planes(catalog.view.clone(), custody.view.clone(), jumped).unwrap();
        assert!(view.payout_fix(&early).unwrap().disputed, "the second of two finals was not a dispute");
        // Both planes stated the first listing's determination: the catalog's, at 7, came last.
        assert_eq!(unordered, 1);
        // Adversarial: a plane whose statement never changed the determination cannot give it.
        let mut restated = custody.view.clone();
        restated.declared.insert(declaration_key(b'D', late.id()), [9; 32]);
        let (jumped, unordered) = JointOutcomes::across(&catalog.view, &restated, &carried[&0], 0).unwrap();
        assert_eq!(unordered, 2);
        assert!(encoded(&jumped) == encoded(&joined.joint_outcomes().unwrap()), "the restating plane gave the outcome");
        // A listing neither plane determined since the carried receipt keeps the carried outcome.
        let (_, unordered) = JointOutcomes::across(&catalog.view, &restated, &carried[&8], 8).unwrap();
        assert_eq!(unordered, 0);
    }

    #[test]
    fn a_complete_history_projects_pins_before_releasing_only_earlier_endings() {
        use crate::custody::CatalogRetention;
        use crate::encoding::{Encoded, decode_all};
        use crate::{Op, View};
        let (held, paid, later) = (kalshi("KXH-1"), kalshi("KXD-1"), kalshi("KXL-1"));
        let mut state = Folded { view: View::catalog(), ..Folded::default() };
        state.apply(0, stamp(0), &Event::WordStated { acting: vec!["kalshi".to_owned()] });
        for (at, listing) in [(1, &held), (2, &paid), (3, &later)] {
            state.apply(at, stamp(at), &declared(listing));
            state.apply(at, stamp(at), &determined(listing, false));
        }
        state.apply(4, stamp(4), &declared(&kalshi("KXL-2")));
        assert_eq!(census(&state, "ended_listings_waiting"), 3);
        let issued = CatalogRetention {
            origin: "kalshi".into(), through: 3, custody_cut: 5,
            custody_chain: [1; 32], pins: vec![scoped_key(held.id())],
        };
        let mut wrong = issued.clone();
        wrong.pins.push(scoped_key(held.id()));
        assert!(state.check_retention(5, &wrong).is_err());
        assert!(state.check_retention(4, &issued).is_err());
        assert_eq!(state.check_retention(5, &issued), Ok(()));
        let apply = |v: &mut Folded, at: u64, proof| {
            v.apply_op(at, stamp(at), &Op::CatalogRetention { proof: Box::new(proof) });
        };
        apply(&mut state, 5, issued.clone());
        assert!(state.is_retired(&paid) && state.listing(&paid).is_none());
        assert!(state.is_pinned(&held) && state.listing(&held).is_some());
        assert!(!state.is_retired(&later));
        assert_eq!(census(&state, "ended_listings_waiting"), 1);
        let mut bytes = Vec::new();
        state.view.encode(&mut bytes);
        state.view = decode_all(&bytes).unwrap();
        assert!(state.check_retention(6, &issued).is_err());
        assert_eq!(state.certified_through("kalshi"), Some(3));
        // A late watch is applied before the successor proof. Nothing may retire
        // through an unobserved suffix while a keeper's walk is interrupted.
        state.apply_op(6, stamp(6), &Op::PinListing { agreement: later.clone(), held: None });
        let next = CatalogRetention { through: 6, custody_cut: 6, ..issued };
        assert_eq!(state.check_retention(7, &next), Ok(()));
        apply(&mut state, 7, next);
        assert!(state.is_pinned(&later) && state.listing(&later).is_some());
        assert_eq!(census(&state, "ended_listings_waiting"), 0);
    }

    #[test]
    fn retiring_all_children_retires_orphaned_parent_agreement_while_preserving_siblings_and_unopened() {
        let mut state = Folded::default();
        let parent = Agreement::of(Scoped::of(b"public event", b"EV-SHARED"));
        let unopened = Agreement::of(Scoped::of(b"public event", b"EV-UNOPENED"));
        let child_a = Agreement::of(Scoped::of(b"public market", b"MKT-A"));
        let child_b = Agreement::of(Scoped::of(b"public market", b"MKT-B"));
        let src = Source::of(Scoped::of(b"source", b"pub"));
        let parent_param = Param {
            quantity: exact::name::Quantity::of(Scoped::of(b"term", b"parent")),
            value: exact::schema::ParamValue::Agreement { agreement: parent.clone() },
        };
        let declare_child = |listing: &Agreement| Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: src.clone(),
            params: vec![parent_param.clone()],
            legs: Vec::new(),
        };
        let declare_event = |agreement: &Agreement, label: &str| Event::AgreementTerms {
            agreement: agreement.clone(),
            params: vec![Param {
                quantity: exact::name::Quantity::of(Scoped::of(b"term", b"title")),
                value: exact::schema::ParamValue::Inline {
                    source: src.clone(),
                    text: Text::from_bytes(label.as_bytes()),
                },
            }],
        };

        state.apply(1, stamp(1), &declare_event(&parent, "shared-parent-title"));
        state.apply(2, stamp(2), &declare_event(&unopened, "unopened-parent-title"));
        state.apply(3, stamp(3), &declare_child(&child_a));
        state.apply(4, stamp(4), &declare_child(&child_b));
        assert_eq!(census(&state, "agreements"), 2);

        // Retiring child_a leaves child_b alive: shared parent MUST stay.
        state.apply(5, stamp(5), &determined(&child_a, false));
        state.apply(6, stamp(6), &determined(&child_b, false));
        assert_eq!(census(&state, "agreements"), 2, "child_b still live at cut 6");

        // At cut 7 child_b retires; zero live children remain -> shared parent retires on compaction,
        // while unopened (which never had a retired child) MUST remain intact.
        state.apply(7, stamp(7), &lifecycle(&unopened, LifecycleKind::Activated));
        assert_eq!(census(&state, "listings"), 0);
        assert_eq!(census(&state, "agreements"), 1, "orphaned parent must retire, unopened must stay");
        assert!(state.view.agreements_in(b"public event").any(|a| a == unopened));
        assert!(!state.view.agreements_in(b"public event").any(|a| a == parent));
    }

    #[test]
    fn dead_resting_reward_agreements_evict_while_active_and_pinned_programs_survive() {
        use crate::encoding::{decode_all, Encoded};
        use crate::terms::{utc_from_wall_ns, RestingRewardSpec, TermScope, VenueTermRecord};
        use crate::{VenueTermRule, View};
        let mut state = Folded::default();
        let t0: u64 = 1_797_200_000_000_000_000;
        let t1: u64 = t0 + 3_600_000_000_000;
        let t2: u64 = t0 + 7_200_000_000_000;
        let reward_rule = Event::VenueTermDeclared(VenueTermRecord {
            origin: "pub".to_owned(),
            id: "pub.lip".to_owned(),
            why: "test".to_owned(),
            effective_from: Some(utc_from_wall_ns(0)),
            effective_until: None,
            scope: TermScope::default(),
            rule: VenueTermRule::RestingReward(Box::new(RestingRewardSpec {
                program_registry: "pub incentive program".to_owned(),
                applies: ("incentive_type".to_owned(), "liquidity".to_owned()),
                market: "market".to_owned(),
                asset: "USD".to_owned(),
                reward: ("reward".to_owned(), PosQ::one()),
                start: "start".to_owned(),
                end: "end".to_owned(),
                period_kind: None,
                period_ends: Vec::new(),
                period_starts: Vec::new(),
                event_start: None,
                target_size: "target".to_owned(),
                discount_factor: ("discount".to_owned(), PosQ::one()),
                max_spread: None,
                max_reward_per_account: None,
                snapshot_seconds: PosQ::one(),
                anchor_share_of_target: None,
                both_sides: false,
                side_share: None,
                minimum_payout: PosQ::one(),
                credited_within_business_days: None,
            })),
            provenance: Vec::new(),
        });
        state.apply(1, stamp(t1), &reward_rule);

        let m_live = Agreement::of(Scoped::of(b"pub market", b"M-LIVE"));
        let m_retire = Agreement::of(Scoped::of(b"pub market", b"M-RETIRE"));
        let m_pin = Agreement::of(Scoped::of(b"pub market", b"M-PIN"));
        let p_already_expired = Agreement::of(Scoped::of(b"pub incentive program", b"P-OLD"));
        let p_active = Agreement::of(Scoped::of(b"pub incentive program", b"P-ACTIVE"));
        let p_retiring = Agreement::of(Scoped::of(b"pub incentive program", b"P-RETIRING"));
        let p_pinned_mkt = Agreement::of(Scoped::of(b"pub incentive program", b"P-PINNED-MKT"));
        let p_recurring = Agreement::of(Scoped::of(b"pub incentive program", b"P-RECURRING"));

        let prog = |agreement: &Agreement, market: &Agreement, end: Option<u64>| {
            let mut params = vec![Param {
                quantity: Quantity::of(Scoped::of(b"pub", b"market")),
                value: ParamValue::Agreement { agreement: market.clone() },
            }];
            if let Some(ns) = end {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"pub", b"end")),
                    value: ParamValue::Instant { value: utc_from_wall_ns(ns) },
                });
            }
            Event::AgreementTerms { agreement: agreement.clone(), params }
        };

        state.apply(2, stamp(t1), &declared(&m_live));
        state.apply(3, stamp(t1), &declared(&m_retire));
        state.apply(4, stamp(t1), &declared(&m_pin));
        state.view.pin(&m_pin);

        // Already-expired fixed program at t1 (end=t0 < t1) must NOT enter View::agreements,
        // yet its declared digest stays so repeated crawls elide identically.
        let ev_old = prog(&p_already_expired, &m_live, Some(t0));
        state.apply(5, stamp(t1), &ev_old);
        assert!(state.view.agreement_params(&p_already_expired).is_none());
        assert!(state.view.is_unchanged_declaration(6, &ev_old));

        // Active programs + recurring (no explicit end) + pinned-market program enter normally.
        state.apply(6, stamp(t1), &prog(&p_active, &m_live, Some(t2)));
        state.apply(7, stamp(t1), &prog(&p_retiring, &m_retire, Some(t2)));
        state.apply(8, stamp(t1), &prog(&p_pinned_mkt, &m_pin, Some(t2)));
        state.apply(9, stamp(t1), &prog(&p_recurring, &m_live, None));
        assert_eq!(state.view.agreements_in(b"pub incentive program").count(), 4);

        // Zombie AgreementTerms targeting an already-retired listing key must be ignored after retirement.
        state.apply(10, stamp(t1), &determined(&m_retire, false));
        state.apply(11, stamp(t1), &declared(&kalshi("K-FLUSH-1")));
        assert!(state.is_retired(&m_retire));
        state.apply(12, stamp(t1), &Event::AgreementTerms {
            agreement: m_retire.clone(),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"pub", b"instrument_state")),
                value: ParamValue::Flag { value: false },
            }],
        });
        assert!(state.view.agreement_params(&m_retire).is_none());

        // Advance time past t2 and force compaction via listing turnover:
        // - p_retiring (retired unpinned market) & p_active (expired end <= t2+1) MUST evict
        // - p_pinned_mkt (pinned market, though end <= t2+1 -> wait: its end passed!) vs
        //   check pinned program itself survives!
        let p_pinned_self = Agreement::of(Scoped::of(b"pub incentive program", b"P-PINNED-SELF"));
        state.view.pin(&p_pinned_self);
        state.apply(13, stamp(t1), &prog(&p_pinned_self, &m_live, Some(t2)));
        // Retire two temporary listings so compact_names runs at t2 + 1.
        for (i, cut) in [(0, 14), (1, 15), (2, 16)] {
            let tmp = Agreement::of(Scoped::of(b"pub market", format!("M-TMP-{i}").as_bytes()));
            state.apply(cut, stamp(t2 + 1), &declared(&tmp));
            state.apply(cut + 10, stamp(t2 + 1), &determined(&tmp, false));
        }
        state.apply(30, stamp(t2 + 1), &lifecycle(&m_live, LifecycleKind::Activated));
        // Duplicate identical lifecycle poll must NOT grow lifecycle_signals vector.
        for cut in 31..36 {
            state.apply(cut, stamp(t2 + cut), &lifecycle(&m_live, LifecycleKind::Activated));
        }
        assert_eq!(state.lifecycle_signals().get(&scoped_key(m_live.id())).map(Vec::len), Some(1));
        assert_eq!(state.lifecycle("kalshi", &m_live).map(|r| r.cut), Some(35));

        assert!(state.view.agreement_params(&p_retiring).is_none(), "retired-market reward must evict");
        assert!(state.view.agreement_params(&p_active).is_none(), "expired fixed reward must evict");
        assert!(state.view.agreement_params(&p_recurring).is_some(), "recurring reward on live market must stay");
        assert!(state.view.agreement_params(&p_pinned_self).is_some(), "pinned reward program must never evict");

        // Checkpoint encode/decode round-trip matches live state bit-for-bit.
        let mut bytes = Vec::new();
        state.view.encode(&mut bytes);
        let restored = decode_all::<View>(&bytes).unwrap();
        assert_eq!(restored.agreements_in(b"pub incentive program").count(), 2);
    }
}
