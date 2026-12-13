//! Incremental invalidation of the current menu, never authorization. A
//! material change schedules one comparison of ALL surviving alternatives;
//! an expiry, release or correction is itself a material change. Keepers and
//! public law revisions remain global even with a disjoint instrument key.
use crate::{economic::policy::Publications, Desk};
use exact::name::Agreement;
use std::collections::{BTreeMap, BTreeSet};
use view::{scoped_key, Event, Key, View};

struct Window {
    members: Vec<Agreement>,
    delivery_terms: BTreeSet<(String, String)>,
}

impl Window {
    fn issued(domain: &intake::forecast::NativeDomain, menu: Option<&intake::forecast::PublicMenu>) -> Self {
        match menu {
            Some(menu) => Self {
                members: menu.members(domain).collect(),
                delivery_terms: menu.deliveries.iter()
                    .map(|d| (d.origin.clone(), d.term_id.clone()))
                    .collect(),
            },
            None => Self {
                members: domain.claims().collect(),
                delivery_terms: BTreeSet::new(),
            },
        }
    }
}

#[derive(Default)]
pub(super) struct Interests {
    /// (exclusive deadline, physical forecast sequence) -> complete support.
    windows: BTreeMap<(u64, u64), Window>,
    observed: BTreeSet<[u8; 32]>,
    claims: BTreeMap<Key, Agreement>,
    books: BTreeSet<Key>,
    invalidated: bool,
    pub(super) trigger: Option<u64>,
    // A forecast expires; a reserve, posting or correction does not. This
    // watermark is private and never selects a public forecast population.
    pub(super) last_funding: Option<u64>,
}
impl Interests {
    pub(super) fn latest(&self) -> Option<u64> {
        self.windows.keys().map(|k| k.1).max()
    }
    pub(super) fn pending_blocks(
        &mut self,
        view: &View,
        stamp: tape::clock::Stamp,
        blocks: impl Fn(&Key) -> bool,
    ) -> bool {
        let Some(last) = view.last_stamp() else {
            return true;
        };
        let Some(bound) = view.clock_uncertainty_ns() else {
            return true;
        };
        let Some(latest) = stamp.wall_ns.max(last.wall_ns).checked_add(bound) else {
            return true;
        };
        if self
            .windows
            .first_key_value()
            .is_some_and(|(key, _)| key.0 <= latest)
        {
            return true;
        }
        let Some(at) = view.current_utc() else {
            return true;
        };
        self.refresh(view, &at);
        if self.books.iter().any(blocks) {
            return true;
        }
        let until = view::terms::utc_from_wall_ns(latest);
        let reached =
            |t: &exact::instant::UtcInstant| at.strictly_before(t) && !until.strictly_before(t);
        view.venue_terms().values().any(|term| {
            term.effective_from
                .iter()
                .chain(&term.effective_until)
                .any(reached)
        }) || self.claims.values().any(|id| {
            view.lifecycle_signals()
                .get(&scoped_key(id.id()))
                .is_some_and(|history| {
                    history
                        .iter()
                        .any(|ev| ev.effective_at.as_ref().is_some_and(reached))
                })
        })
    }
    pub(super) fn active_issues(&self) -> impl Iterator<Item = u64> + '_ {
        self.windows.keys().map(|key| key.1)
    }
    /// A run of physical receipts can precede a single comparison. Resolve
    /// the complete support once against the view at that comparison's cut.
    pub(super) fn refresh(&mut self, view: &View, at: &exact::instant::UtcInstant) {
        if !self.invalidated {
            return;
        }
        self.invalidated = false;
        self.claims.clear();
        self.books.clear();
        if self.windows.is_empty() {
            return;
        }
        for id in self
            .windows
            .values()
            .flat_map(|window| &window.members)
            .chain(
                view.open_reserves()
                    .values()
                    .filter_map(|r| r.listing.as_ref()),
            )
            .chain(view.liquidity_reservations().values().flat_map(|r| {
                r.uses
                    .iter()
                    .flat_map(|u| [&u.native.listing, &u.resource.canonical_listing])
            }))
        {
            self.claims.insert(scoped_key(id.id()), id.clone());
        }
        for p in view.positions().values() {
            self.claims
                .insert(scoped_key(p.listing.id()), p.listing.clone());
        }
        self.books.extend(self.claims.keys().cloned());
        let origins = view
            .venue_terms()
            .iter()
            .filter(|(_, term)| matches!(term.rule, view::VenueTermRule::SharedBookMirror(_)))
            .map(|(k, _)| k.0.as_str())
            .collect::<BTreeSet<_>>();
        for id in self.claims.values() {
            for o in &origins {
                if let Ok(Some(m)) = view.shared_book_mirror_binding(o, id, at) {
                    self.books.insert(scoped_key(m.canonical_listing.id()));
                }
            }
        }
    }
    pub(super) fn observe(
        &mut self,
        desk: &Desk,
        out: &intake::FoldOutcome,
        clock: tape::clock::Stamp,
        ended: bool,
    ) -> Result<(), String> {
        self.trigger = None;
        if ended {
            self.windows.clear();
            self.claims.clear();
            self.books.clear();
            self.invalidated = false;
        }
        let old = self.latest();
        let mut changed = false;
        while self
            .windows
            .first_key_value()
            .is_some_and(|(k, _)| k.0 <= clock.wall_ns)
        {
            self.windows.pop_first();
            changed = true;
        }
        if let Some(loc) = out.forecast_receipt {
            if self.observed.insert(loc.0) {
                let m = intake::forecast::Manifest::load(&desk.blob_store(), loc)?;
                if let Some(o) = &m.observation {
                    let end = o.before_ns.min(m.close_wall_ns);
                    if end > clock.wall_ns {
                        self.windows.insert((end, out.cut), Window::issued(&m.domain, o.menu.as_ref()));
                    }
                }
            }
            // A late or non-registered forecast still has a transcript.
            self.trigger = Some(out.cut);
            changed = true;
        }
        let view = desk.view();
        let mut funding = view.last_capital_change() == Some(out.cut)
            || view.last_keeper_change() == Some(out.cut);
        let active = !self.windows.is_empty();
        for ev in &out.events {
            match ev {
                Event::BookSnapshot { listing, .. }
                | Event::BookUpdates { listing, .. }
                | Event::TradePrint { listing, .. } => {
                    if active && (self.invalidated || self.books.contains(&scoped_key(listing.id()))) {
                        self.trigger = self.trigger.or(old);
                    }
                }
                Event::ForecastIssued { .. } => {}
                Event::ListingDeclared { .. }
                | Event::AgreementTerms { .. }
                | Event::VenueTermDeclared(_)
                | Event::RfqSignal { .. }
                | Event::Determination { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. } => changed |= active,
                Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::AccountSourceServed { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::HistoryWindow { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. } => funding = true,
            }
        }
        if funding {
            self.last_funding = Some(out.cut);
            changed |= active;
        }
        if changed {
            self.invalidated = true;
            self.trigger = self.trigger.or_else(|| self.latest()).or(old);
        }
        Ok(())
    }
    /// At the current cut every viable allocation's term ids must have
    /// completed compilation. Unrelated jobs do not hold this barrier.
    pub(super) fn ready(&self, view: &View, docs: &Publications) -> Result<bool, String> {
        for (origin, term) in self.windows.values().flat_map(|w| &w.delivery_terms) {
            if docs.waiting(view, origin, term) {
                return Ok(false);
            }
        }
        let at = view.current_utc().ok_or("no publication time")?;
        for claim in self.claims.values() {
            let Some(listing) = view.listing(claim) else {
                continue;
            };
            for ledger in view.accounts().values() {
                let origin = &ledger.origin;
                if let Ok(terms) =
                    crate::decide::venue_terms_at(view, origin, &ledger.account, &listing, &at)
                {
                    if terms
                        .term_ids_used
                        .iter()
                        .any(|id| docs.waiting(view, origin, id))
                    {
                        return Ok(false);
                    }
                }
                if let Ok(Some(m)) = view.shared_book_mirror_binding(origin, claim, &at) {
                    if docs.waiting(view, origin, &m.term.id) {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }
}
