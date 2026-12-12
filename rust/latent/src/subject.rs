//! Subject identity for the latent state.
//!
//! Every domain event moves only the subject(s) it concerns (`move_changes_exactly_own_part`):
//! - Listings and parent agreements (`Subject::Agreement`)
//! - The desk’s interventions, keyed by listing and isolated from exogenous reads
//! - Governing text sources (`Subject::Source`)
//! - External reported quantities (`Subject::Reported`)
//! - Clock and operational conditions (`Subject::Desk`). Private custody never names a subject.
//!
//! Storage keys carry canonical length-prefixed bytes for `BTreeMap` indexing alone; no value the
//! model computes depends on key order or name bytes.

use exact::name::{Agreement, Party, Quantity, Scoped, Source};
use view::Event;

pub(crate) fn quantity_key(quantity: &Quantity) -> Vec<u8> {
    let mut out = Vec::new();
    put_scoped(&mut out, quantity.id());
    out
}

/// One subject whose filter the latent state maintains.
#[derive(Clone, PartialEq, Eq)]
pub enum Subject {
    Agreement(Agreement),
    /// Observed order and fill features for action-conditioned reads only.
    Intervention(Agreement),
    Source(Source),
    Reported {
        party: Party,
        quantity: Quantity,
    },
    Desk,
}

impl Subject {
    /// Every subject that one canonical `view::Event` moves.
    pub fn of_event(event: &Event) -> Vec<Subject> {
        match event {
            Event::ListingDeclared { listing, .. }
            | Event::BookSnapshot { listing, .. }
            | Event::BookUpdates { listing, .. }
            | Event::TradePrint { listing, .. }
            | Event::RfqSignal {
                listing,
                action: view::RfqAction::Created | view::RfqAction::Deleted,
                ..
            }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing } => {
                vec![Subject::Agreement(listing.clone())]
            }
            Event::AgreementTerms { agreement, .. } => vec![Subject::Agreement(agreement.clone())],
            Event::VenueTermDeclared(_)
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::AccountSourceServed { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::PositionAttested { .. }
            | Event::BalanceAttested { .. }
            | Event::CashPosting { .. }
            | Event::HistoryWindow { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => Vec::new(),
            Event::StreamTick {
                party, quantity, ..
            }
            | Event::OfficialRelease {
                party, quantity, ..
            } => vec![Subject::Reported {
                party: party.clone(),
                quantity: quantity.clone(),
            }],
            Event::LifecycleSignal { target, .. } => vec![Subject::Agreement(target.clone())],
            Event::ClockReading { .. } | Event::Maintenance { .. } => vec![Subject::Desk],
            Event::RfqSignal {
                listing,
                action:
                    view::RfqAction::QuoteCreated
                    | view::RfqAction::QuoteAccepted
                    | view::RfqAction::QuoteExecuted,
                ..
            }
            | Event::Fill { listing, .. }
            | Event::OrderState { listing, .. } => {
                vec![Subject::Intervention(listing.clone())]
            }
            Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } => {
                vec![Subject::Source(source.clone())]
            }
        }
    }

    pub(crate) fn is_world(&self) -> bool {
        !matches!(self, Subject::Intervention(_))
    }

    /// Storage key (length-prefixed tag + components). Never passed to model weights.
    pub(crate) fn key(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Subject::Agreement(agreement) => {
                out.push(0);
                put_scoped(&mut out, agreement.id());
            }
            Subject::Intervention(listing) => {
                out.push(1);
                put_scoped(&mut out, listing.id());
            }
            Subject::Source(source) => {
                out.push(2);
                put_scoped(&mut out, source.id());
            }
            Subject::Reported { party, quantity } => {
                out.push(3);
                put_scoped(&mut out, party.id());
                put_scoped(&mut out, quantity.id());
            }
            Subject::Desk => out.push(4),
        }
        out
    }

    pub(crate) fn name_bytes(&self) -> usize {
        let of = |s: &Scoped| s.registry().len() + s.code().len();
        match self {
            Subject::Agreement(agreement) | Subject::Intervention(agreement) => of(agreement.id()),
            Subject::Source(source) => of(source.id()),
            Subject::Reported { party, quantity } => of(party.id()) + of(quantity.id()),
            Subject::Desk => 0,
        }
    }
}

pub(crate) fn put_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&bytes.len().to_le_bytes());
    out.extend_from_slice(bytes);
}

pub(crate) fn put_scoped(out: &mut Vec<u8>, scoped: &Scoped) {
    put_bytes(out, scoped.registry());
    put_bytes(out, scoped.code());
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::name::Asset;
    use exact::num::Q;

    #[test]
    fn private_position_snapshots_have_no_predictive_subject() {
        let listing = Agreement::of(Scoped::of(b"control", b"position"));
        for asset in [None, Some(Asset::of(Scoped::of(b"asset", b"USD")))] {
            let event = Event::PositionAttested {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset,
                listing: listing.clone(),
                qty: Q::from_u64(5),
                cost_basis: Some(Q::one()),
                realized_pnl: Some(Q::one()),
                unrealized_pnl: Some(Q::one().neg()),
            };
            assert!(Subject::of_event(&event).is_empty());
            assert!(event.is_permanent());
        }
        let public = Event::TradePrint {
            origin: "control".to_owned(),
            listing,
            side: None,
            price: Q::one(),
            qty: Q::one(),
            trade_id: "trade".to_owned(),
            event_ts: None,
            sending_ts: None,
        };
        assert!(matches!(
            Subject::of_event(&public).as_slice(),
            [Subject::Agreement(_)]
        ));
    }
}
