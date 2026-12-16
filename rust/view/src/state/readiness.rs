//! Local execution evidence. Only the live fold owns publishers.
//! A restored or cloned view cannot prolong an outstanding authorization.
use super::*;
use std::sync::{Arc, Mutex, Weak};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};

#[derive(Ord, PartialOrd, Eq, PartialEq)]
enum Input {
    Listing(Key),
    ListingCode(Vec<u8>),
    Source(Key),
    Venue(String),
    Account(String, String),
    Tender(String, String),
    TenderReader(String, String, String),
    Depth,
    Book(String, Key),
    Resting(String, String),
    Word,
}

#[derive(Default)]
pub(super) struct Bindings {
    publishers: Mutex<BTreeMap<Input, Publisher>>,
    incomplete: BTreeSet<ReserveKey>,
    integrity: std::sync::OnceLock<Arc<DepthIntegrity>>,
}

type Listener = dyn Fn() + Send + Sync;

#[derive(Default, Clone)]
struct Listeners(Vec<Weak<AtomicBool>>, Vec<Weak<Listener>>);

impl Listeners {
    fn subscribe(&mut self, dirty: &Arc<AtomicBool>) {
        let weak = Arc::downgrade(dirty);
        self.0.retain(|listener| listener.strong_count() > 0);
        if !self.0.iter().any(|listener| listener.ptr_eq(&weak)) {
            self.0.push(weak);
        }
    }

    fn notify(&mut self, listener: &Arc<Listener>) {
        let weak = Arc::downgrade(listener);
        self.1.retain(|item| item.strong_count() > 0);
        if !self.1.iter().any(|item| item.ptr_eq(&weak)) {
            self.1.push(weak);
        }
    }

    fn wake(&self) {
        for listener in self.1.iter().filter_map(Weak::upgrade) {
            listener();
        }
        for dirty in self.0.iter().filter_map(Weak::upgrade) {
            dirty.store(true, Ordering::Release);
        }
    }
}

// The WAL folds submission and rights separately. Between them every reader
// must refuse. Only readers that encountered the gap need a retry on closure.
// A single writer owns the key set. Exercise only reads this notification.
#[derive(Default)]
pub(crate) struct DepthIntegrity {
    state: AtomicU8,
    listeners: Mutex<Listeners>,
}

impl DepthIntegrity {
    const COMPLETE: u8 = 0;
    const GAP: u8 = 1;
    const RETRY: u8 = 2;

    pub(crate) fn complete(&self) -> bool {
        if self.state.load(Ordering::Acquire) == Self::COMPLETE {
            return true;
        }
        // If completion raced this check it either sees RETRY and wakes us,
        // or the failed exchange observes COMPLETE and we can proceed.
        self.state.compare_exchange(Self::GAP, Self::RETRY, Ordering::AcqRel, Ordering::Acquire)
            == Err(Self::COMPLETE)
    }

    pub(crate) fn notify(&self, listener: &Arc<Listener>) {
        self.listeners.lock().expect("depth subscribers").notify(listener);
    }

    pub(crate) fn on_retry(&self, dirty: &Arc<AtomicBool>) {
        self.listeners.lock().expect("depth subscribers").subscribe(dirty);
    }
}

/// A prepared dependency has one irreversible withdrawal and may wake more
/// than one consumer. Registration and withdrawal cannot miss one another.
pub(super) struct Revision {
    current: AtomicBool,
    listeners: Mutex<Listeners>,
}

impl Revision {
    pub(super) fn new() -> Self {
        Self { current: AtomicBool::new(true), listeners: Mutex::default() }
    }

    pub(super) fn current(&self) -> bool {
        self.current.load(Ordering::Acquire)
    }

    pub(super) fn on_invalidate(&self, dirty: &Arc<AtomicBool>) {
        let mut listeners = self.listeners.lock().expect("revision subscribers");
        if !self.current() {
            dirty.store(true, Ordering::Release);
            return;
        }
        listeners.subscribe(dirty);
    }

    pub(super) fn notify(&self, listener: &Arc<Listener>) {
        let mut listeners = self.listeners.lock().expect("revision subscribers");
        if self.current() {
            listeners.notify(listener);
        } else {
            drop(listeners);
            listener();
        }
    }

    pub(super) fn invalidate(&self) {
        if !self.current.swap(false, Ordering::AcqRel) {
            return;
        }
        let listeners = std::mem::take(&mut *self.listeners.lock().expect("revision subscribers"));
        listeners.wake();
    }
}

type Subscribers = Mutex<Option<Vec<Weak<Revision>>>>;

// A subscriber may temporarily hold a strong reference while registering.
// Removal must revoke even then, before the ledger advances to the new cut.
struct Publisher(Arc<Subscribers>);

impl Default for Publisher {
    fn default() -> Self {
        Self(Arc::new(Mutex::new(Some(Vec::new()))))
    }
}

impl Drop for Publisher {
    fn drop(&mut self) {
        let subscribers = self.0.lock().expect("custody subscriptions").take();
        for ticket in subscribers.into_iter().flatten() {
            if let Some(valid) = ticket.upgrade() {
                valid.invalidate();
            }
        }
    }
}

impl Clone for Bindings {
    fn clone(&self) -> Self {
        Self::default()
    }
}

pub struct CustodyBinding(Vec<Weak<Subscribers>>);

/// Every member of one alternative observes the same irreversible withdrawal.
pub struct CustodyValidity(Arc<Revision>);

impl CustodyValidity {
    pub(crate) fn notify(&self, listener: &Arc<Listener>) {
        self.0.notify(listener);
    }

    pub fn current(&self) -> bool {
        self.0.current()
    }

    pub(crate) fn on_invalidate(&self, dirty: &Arc<AtomicBool>) {
        self.0.on_invalidate(dirty);
    }
}

impl CustodyBinding {
    /// A revision between the ledger read and subscription drops the
    /// publisher. Never attach to a replacement at the same coordinate.
    pub fn subscribe<'a>(inputs: impl Iterator<Item = &'a Self>) -> CustodyValidity {
        let valid = Arc::new(Revision::new());
        let mut seen = BTreeSet::new();
        for input in inputs.flat_map(|binding| binding.0.iter()) {
            if !seen.insert(input.as_ptr()) {
                continue;
            }
            let Some(publisher) = input.upgrade() else {
                valid.invalidate();
                break;
            };
            let mut subscribers = publisher.lock().expect("custody subscriptions");
            let Some(watchers) = subscribers.as_mut() else {
                valid.invalidate();
                break;
            };
            if watchers.len() == watchers.capacity() {
                watchers.retain(|weak| weak.strong_count() != 0);
            }
            watchers.push(Arc::downgrade(&valid));
        }
        CustodyValidity(valid)
    }
}

impl Bindings {
    pub(super) fn depth_gap(&mut self, key: &ReserveKey, missing: bool) {
        // No prepared reader can precede the first successful live integrity
        // check. Restores and snapshots have their own publishers.
        let Some(integrity) = self.integrity.get() else { return };
        if missing {
            if self.incomplete.is_empty() {
                integrity.state.store(DepthIntegrity::GAP, Ordering::Release);
            }
            self.incomplete.insert(key.clone());
        } else if self.incomplete.remove(key) && self.incomplete.is_empty()
            && integrity.state.swap(DepthIntegrity::COMPLETE, Ordering::AcqRel) == DepthIntegrity::RETRY
        {
            let listeners = integrity.listeners.lock().expect("depth subscribers").clone();
            listeners.wake();
        }
    }

    pub(super) fn depth_changed(&mut self) {
        self.publishers.get_mut().expect("custody bindings").remove(&Input::Depth);
    }

    pub(super) fn book_changed(&mut self, origin: &str, listing: &Agreement) {
        let inputs = self.publishers.get_mut().expect("custody bindings");
        if !inputs.is_empty() {
            inputs.remove(&Input::Book(origin.to_owned(), scoped_key(listing.id())));
        }
    }

    pub(super) fn resting_changed(&mut self, key: &ReserveKey) {
        let inputs = self.publishers.get_mut().expect("custody bindings");
        if !inputs.is_empty() {
            inputs.remove(&Input::Resting(key.0.clone(), key.1.clone()));
        }
    }

    pub(super) fn account_changed(&mut self, origin: &str, account: &str) {
        let inputs = self.publishers.get_mut().expect("custody bindings");
        if !inputs.is_empty() {
            inputs.remove(&Input::Account(origin.to_owned(), account.to_owned()));
        }
    }

    // Competing orders share an invitation even if their accounts have no
    // recourse link. The durable sender still needs the feed witness for
    // dispatch, so only withdraw funding proofs at this boundary.
    pub(super) fn tender_readers<'a>(
        &'a mut self, origin: &'a str, id: &'a str,
    ) -> impl Iterator<Item = &'a str> {
        let start = Input::TenderReader(origin.to_owned(), id.to_owned(), String::new());
        self.publishers.get_mut().expect("custody bindings").range(start..)
            .map_while(move |(input, _)| {
                let Input::TenderReader(venue, tender, account) = input else { return None };
                (venue == origin && tender == id).then_some(account.as_str())
            })
    }

    pub(super) fn tender(&mut self, key: &(String, String)) {
        let index = self.publishers.get_mut().expect("custody bindings");
        if !index.is_empty() {
            index.remove(&Input::Tender(key.0.clone(), key.1.clone()));
        }
    }

    pub(super) fn repin(&mut self, key: &Key) {
        self.publishers.get_mut().expect("custody bindings").remove(&Input::Listing(key.clone()));
    }

    pub(super) fn listing_changed(&mut self, key: &Key) {
        let inputs = self.publishers.get_mut().expect("custody bindings");
        if !inputs.is_empty() {
            inputs.remove(&Input::Listing(key.clone()));
            inputs.remove(&Input::ListingCode(key.1.clone()));
        }
    }

    pub(super) fn observe(&mut self, event: &Event) {
        let inputs = self.publishers.get_mut().expect("custody bindings");
        if inputs.is_empty() {
            return;
        }
        let changed = match event {
            Event::ListingDeclared { listing, .. } => return self.listing_changed(&scoped_key(listing.id())),
            Event::AgreementTerms { agreement: listing, .. }
            | Event::LifecycleSignal { target: listing, .. }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing } => Input::Listing(scoped_key(listing.id())),
            Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } =>
                Input::Source(scoped_key(source.id())),
            Event::VenueTermDeclared(term) => Input::Venue(term.origin.clone()),
            Event::Maintenance { origin, .. } => Input::Venue(origin.clone()),
            // The account and RFQ folds distinguish repeated sightings from revisions.
            Event::AccountLifecycle { .. } | Event::AccountTerms { .. }
            | Event::RfqSignal { .. } => return,
            Event::WordStated { .. } => Input::Word,
            // Posting identities and cumulative fills determine remaining resting
            // size, even when the order was entered through a different account.
            Event::Fill { origin, account, .. } | Event::OrderState { origin, account, .. }
            | Event::AccountEvidence { origin, account, fact: AccountFact::OrderCancellation { .. }, .. } =>
                Input::Resting(origin.clone(), account.clone()),
            // Submission and dispatch are observed at reserve and reservation mutation.
            Event::OrderSubmitted { .. } | Event::OrderDispatched { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. } | Event::PositionEvidence { .. }
            | Event::AccountSourceServed { .. } | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. } | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. } | Event::TradePrint { .. } | Event::StreamTick { .. }
            | Event::ForecastIssued { .. } | Event::ClockReading { .. }
            | Event::OfficialRelease { .. } => return,
        };
        inputs.remove(&changed);
    }
}

impl View {
    /// A new preparation supersedes the templates held by the previous
    /// decision. Retain any evidence still referenced by an in-flight write.
    pub fn prune_custody_bindings(&self) {
        self.bindings.publishers.lock().expect("custody bindings")
            .retain(|_, token| {
                let mut subscribers = token.0.lock().expect("custody subscriptions");
                let watchers = subscribers.as_mut().expect("live publisher");
                watchers.retain(|weak| weak.strong_count() != 0);
                !watchers.is_empty() || Arc::weak_count(&token.0) != 0
            });
    }

    pub(crate) fn depth_integrity(&self) -> Arc<DepthIntegrity> {
        Arc::clone(self.bindings.integrity.get_or_init(Arc::default))
    }

    pub(crate) fn bind_depth(
        &self, origin: &str, listing: &Agreement, names: &BTreeMap<Key, Agreement>,
        keys: BTreeSet<Key>, sources: BTreeSet<Key>,
    ) -> CustodyBinding {
        let mut deps = BTreeSet::from([Input::Depth, Input::ListingCode(listing.id().code().to_vec())]);
        deps.extend(keys.into_iter().map(Input::Listing));
        deps.extend(sources.into_iter().map(Input::Source));
        deps.extend(names.keys().map(|key| Input::Book(origin.to_owned(), key.clone())));
        for (key, reserve) in &self.open_reserves {
            if key.0 == origin && reserve.listing.as_ref().is_some_and(|id| names.contains_key(&scoped_key(id.id()))) {
                deps.insert(Input::Resting(key.0.clone(), key.1.clone()));
            }
        }
        self.binding(deps)
    }

    pub fn bind_venue(&self, origin: &str, at: &UtcInstant) -> (CustodyBinding, Option<UtcInstant>) {
        let mut deps = BTreeSet::from([Input::Venue(origin.to_owned())]);
        let mut until: Option<UtcInstant> = None;
        for (_, term) in self.venue_terms.range((origin.to_owned(), String::new())..)
            .take_while(|((venue, _), _)| venue == origin)
        {
            for citation in &term.provenance {
                deps.insert(Input::Source(scoped_key(citation.version.source.id())));
            }
            for end in [&term.effective_from, &term.effective_until].into_iter().flatten() {
                if !at.starts_at_or_after(end) && until.as_ref().is_none_or(|old| old.starts_at_or_after(end)) {
                    until = Some(end.clone());
                }
            }
        }
        (self.binding(deps), until)
    }

    pub fn bind_custody(
        &self,
        origin: &str,
        account: &str,
        listings: &[Agreement],
        tender: Option<&str>,
    ) -> CustodyBinding {
        let mut deps = BTreeSet::from([
            Input::Venue(origin.to_owned()),
            Input::Account(origin.to_owned(), account.to_owned()),
            Input::Word,
        ]);
        if let Some(id) = tender {
            // Track claim transitions from this cut. Reader membership has
            // the same lifetime and pruning as the grant's other inputs.
            self.reservation_index();
            deps.insert(Input::Tender(origin.to_owned(), id.to_owned()));
            deps.insert(Input::TenderReader(origin.to_owned(), id.to_owned(), account.to_owned()));
        }
        for listing in listings {
            // Native code resolution selects the first matching registry.
            deps.insert(Input::ListingCode(listing.id().code().to_vec()));
            for key in self.agreement_lineage_keys(listing) {
                if let Some(raw) = self.listings.get(&key) {
                    deps.insert(Input::Source(scoped_key(&self.names.scoped(raw.constituting_source))));
                }
                deps.insert(Input::Listing(key));
            }
            if let Some(pin) = self.held_pin(&scoped_key(listing.id())) {
                for param in pin.params.iter().chain(pin.agreements.iter().flat_map(|(_, params)| params)) {
                    if let ParamValue::Source { source } = &param.value {
                        deps.insert(Input::Source(scoped_key(source.id())));
                    }
                }
            }
        }
        self.binding(deps)
    }

    fn binding(&self, deps: BTreeSet<Input>) -> CustodyBinding {
        let mut index = self.bindings.publishers.lock().expect("custody bindings");
        CustodyBinding(deps.into_iter().map(|dep| {
            Arc::downgrade(&index.entry(dep).or_default().0)
        }).collect())
    }
}

type Missing = BTreeMap<(String, Key), usize>;
type Pins = BTreeMap<Key, crate::custody::Pinned>;

/// Only missing coordinates occupy this index. The first query after
/// restore reconstructs all references from the canonical account rows.
#[derive(Default, Clone)]
pub(super) struct Adoption(pub(super) std::sync::OnceLock<Missing>);

impl Adoption {
    pub(super) fn adopted(&mut self, pins: &Pins, key: &Key, origin: &str) {
        if pins.get(key).is_some_and(|old| old.origin != origin) {
            self.0.take();
        } else if let Some(index) = self.0.get_mut() {
            index.remove(&(origin.to_owned(), key.clone()));
        }
    }

    pub(super) fn retain(index: &mut Missing, pins: &Pins, origin: &str, key: &Key) {
        if !key.1.is_empty() && pins.get(key).is_none_or(|held| held.origin != origin) {
            *index.entry((origin.to_owned(), key.clone())).or_default() += 1;
        }
    }

    pub(super) fn release(index: &mut Missing, origin: &str, key: &Key) {
        let coord = (origin.to_owned(), key.clone());
        if let Some(count) = index.get_mut(&coord) {
            *count -= 1;
            if *count == 0 {
                index.remove(&coord);
            }
        }
    }

    pub(super) fn add(&mut self, pins: &Pins, origin: &str, listing: &Agreement) {
        if let Some(index) = self.0.get_mut() {
            Self::retain(index, pins, origin, &scoped_key(listing.id()));
        }
    }

    pub(super) fn remove(&mut self, origin: &str, listing: &Agreement) {
        if let Some(index) = self.0.get_mut() {
            Self::release(index, origin, &scoped_key(listing.id()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn withdrawal_revokes_during_registration_and_replacement_cannot_rearm() {
        let mut view = View::default();
        let input = || BTreeSet::from([Input::Tender("venue".into(), "offer".into())]);
        let old = view.binding(input());
        let active = CustodyBinding::subscribe(std::iter::once(&old));
        let registering = old.0[0].upgrade().expect("publisher during registration");
        view.bindings.tender(&("venue".into(), "offer".into()));
        let replacement = view.binding(input());
        assert!(!active.current());
        assert!(!CustodyBinding::subscribe(std::iter::once(&old)).current());
        assert!(CustodyBinding::subscribe(std::iter::once(&replacement)).current());
        drop(registering);
    }
}
