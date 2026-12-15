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
            Event::RfqSignal { origin, rfq_id, .. } => Input::Tender(origin.clone(), rfq_id.clone()),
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
        let mut index = self.bindings.0.lock().expect("custody bindings");
        CustodyBinding(deps.into_iter().map(|dep| {
            Arc::downgrade(index.entry(dep).or_default())
        }).collect())
    }
}
