//! Local execution evidence. Only the live fold owns strong references.
//! A restored or cloned view cannot prolong an outstanding authorization.
use super::*;
use std::sync::{Arc, Mutex, Weak};

#[derive(Ord, PartialOrd, Eq, PartialEq)]
enum Input {
    Listing(Key),
    Source(Key),
    Venue(String),
    Account(String, String),
    Tender(String, String),
    Word,
}

#[derive(Default)]
pub(super) struct Bindings(Mutex<BTreeMap<Input, Arc<()>>>);

impl Clone for Bindings {
    fn clone(&self) -> Self {
        Self::default()
    }
}

#[derive(Clone, Debug)]
pub struct CustodyBinding(Vec<Weak<()>>);

impl CustodyBinding {
    pub fn current(&self) -> bool {
        self.0.iter().all(|token| token.strong_count() != 0)
    }
}

impl Bindings {
    pub(super) fn tender(&mut self, key: &(String, String)) {
        let index = self.0.get_mut().expect("custody bindings");
        if !index.is_empty() {
            index.remove(&Input::Tender(key.0.clone(), key.1.clone()));
        }
    }

    pub(super) fn repin(&mut self, key: &Key) {
        self.0.get_mut().expect("custody bindings").remove(&Input::Listing(key.clone()));
    }

    pub(super) fn observe(&mut self, event: &Event) {
        let inputs = self.0.get_mut().expect("custody bindings");
        if inputs.is_empty() {
            return;
        }
        let changed = match event {
            Event::ListingDeclared { listing, .. }
            | Event::AgreementTerms { agreement: listing, .. }
            | Event::LifecycleSignal { target: listing, .. }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing } => Input::Listing(scoped_key(listing.id())),
            Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } =>
                Input::Source(scoped_key(source.id())),
            Event::VenueTermDeclared(term) => Input::Venue(term.origin.clone()),
            Event::Maintenance { origin, .. } => Input::Venue(origin.clone()),
            Event::AccountLifecycle { origin, account, .. }
            | Event::AccountTerms { origin, account, .. } => Input::Account(origin.clone(), account.clone()),
            // The RFQ fold distinguishes repeated sightings from changed terms.
            Event::RfqSignal { .. } => return,
            Event::WordStated { .. } => Input::Word,
            // Funding, exposure and depth are checked at the actual admission
            // cut, including the part of the WAL still ahead of the fold.
            Event::OrderSubmitted { .. } | Event::OrderDispatched { .. }
            | Event::Fill { .. } | Event::OrderState { .. } | Event::CashPosting { .. }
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
        self.bindings.0.lock().expect("custody bindings")
            .retain(|_, token| Arc::weak_count(token) != 0);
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
            deps.insert(Input::Tender(origin.to_owned(), id.to_owned()));
        }
        for listing in listings {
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
        let mut index = self.bindings.0.lock().expect("custody bindings");
        CustodyBinding(deps.into_iter().map(|dep| {
            Arc::downgrade(index.entry(dep).or_default())
        }).collect())
    }
}
