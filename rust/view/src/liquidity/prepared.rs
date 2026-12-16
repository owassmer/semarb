//! Freeze declaration and custody evidence for a single authoritative market cell.
//! Prices, observations, capacity and the unconsumed WAL tail remain exercise inputs.
use super::*;
use crate::state::{CustodyBinding, CustodyValidity, Resting};
use exact::name::Scoped;

pub(super) struct BookPlan {
    pub(super) agreement: Agreement,
    pub(super) records: Vec<Mag>,
    pub(super) binding: Result<Option<Arc<SharedBookMirrorBinding>>, MirrorResolutionError>,
    canonical_records: Option<Vec<Mag>>,
    pub(super) authority_retired: bool,
}

impl BookPlan {
    pub(super) fn resolve(
        view: &View, origin: &str, listing: Listing, at: &UtcInstant, has_mirrors: bool,
        market: Option<&Market>,
    ) -> Option<Self> {
        if retired(view, origin, &listing, at) {
            return None;
        }
        let binding = if has_mirrors {
            view.shared_book_mirror_binding(origin, &listing.agreement, at)
                .map(|binding| binding.map(Arc::new))
        } else {
            Ok(None)
        };
        let canonical = match &binding {
            Ok(Some(mirror)) if market.is_none_or(|m| m.book(origin, &mirror.canonical_listing).is_some()) =>
                view.listing(&mirror.canonical_listing),
            Ok(Some(_)) => None,
            Ok(None) | Err(_) => None,
        };
        Some(Self {
            agreement: listing.agreement,
            records: listing.records,
            binding,
            authority_retired: canonical.as_ref().is_some_and(|row| retired(view, origin, row, at)),
            canonical_records: canonical.map(|row| row.records),
        })
    }

    pub(super) fn authority_records(&self) -> Option<&[Mag]> {
        match self.binding {
            Ok(None) => Some(&self.records),
            Ok(Some(_)) | Err(_) => self.canonical_records.as_deref(),
        }
    }
}

struct Candidate {
    plan: BookPlan,
    // An alias outside the order and ledger roster joins only if the WAL names it.
    in_scope: bool,
}

/// Evidence for one order's custody cell. A subsequent fold can withdraw this
/// binding, including a fill or reservation in a different account.
pub struct PreparedBook {
    origin: String,
    authority: Agreement,
    candidates: Vec<Candidate>,
    consumed: Consumed,
    outstanding: BTreeMap<ReserveKey, RecordedLiquidityReservation>,
    resting: Vec<Resting>,
    validity: CustodyValidity,
    integrity: Arc<crate::state::DepthIntegrity>,
    from: UtcInstant,
    until: Option<UtcInstant>,
}

fn failure(error: ReservationBindingError) -> String {
    format!("liquidity_reservation_binding:{error:?}")
}

impl PreparedBook {
    pub fn bind(view: &View, origin: &str, listing: &Agreement, at: &UtcInstant) -> Result<Self, String> {
        let index = view.reservation_index();
        let integrity = view.depth_integrity();
        if !integrity.complete() {
            return Err("liquidity_binding_incomplete".into());
        }
        check_records(view).map_err(failure)?;
        if view.is_in_maintenance(origin) {
            return Err("liquidity_origin_in_maintenance".into());
        }
        let binding = view.shared_book_mirror_binding(origin, listing, at)
            .map_err(|error| format!("liquidity_mirror:{error:?}"))?;
        let authority = match binding {
            Some(mirror) => mirror.canonical_listing,
            None => listing.clone(),
        };
        let mut names = BTreeMap::from([
            (scoped_key(listing.id()), listing.clone()),
            (scoped_key(authority.id()), authority.clone()),
        ]);
        // Invert each declaration only to discover possible aliases. Resolve the
        // actual scope, precedence, provenance and activity through the live resolver.
        for term in view.structural_venue_terms_for(origin) {
            let VenueTermRule::SharedBookMirror(rule) = &term.rule else { continue };
            let Ok(code) = std::str::from_utf8(authority.id().code()) else { continue };
            let Some(alias_code) = rule.alias_code(code) else {
                continue;
            };
            let alias = Agreement::of(Scoped::of(authority.id().registry(), alias_code.as_bytes()));
            names.insert(scoped_key(alias.id()), alias);
        }
        // Inherited declaration fields are resolved at the fold's own time.
        // A term boundary between that cut and exercise requires fresh evidence.
        let folded_at = view.current_utc();
        let start = folded_at.as_ref().filter(|time| at.starts_at_or_after(time));
        let (venue, mut until) = view.bind_venue(origin, match start {
            Some(time) => time,
            None => at,
        });
        let resting: Vec<_> = view.resting_orders().into_iter()
            .filter(|row| row.key.0 == origin && names.contains_key(&scoped_key(row.listing.id())))
            .collect();
        let mut sources = BTreeSet::new();
        let mut deps = BTreeSet::new();
        let mut candidates = Vec::new();
        for (key, id) in &names {
            deps.extend(view.agreement_lineage_keys(id));
            let Some(row) = view.listing(id) else { continue };
            sources.insert(scoped_key(row.constituting_source.id()));
            for param in &row.params {
                if let ParamValue::Source { source } = &param.value {
                    sources.insert(scoped_key(source.id()));
                }
            }
            let mut boundary = |end: &UtcInstant| {
                if !at.starts_at_or_after(end) && until.as_ref().is_none_or(|old| old.starts_at_or_after(end)) {
                    until = Some(end.clone());
                }
            };
            if let crate::ScheduledTradingClose::Declared(close) = row.scheduled_trading_close() {
                boundary(&close);
            }
            for target in lifecycle_targets(&row) {
                if let Some(events) = view.lifecycle_signals().get(&target) {
                    for event in events.iter().filter(|event| event.origin == origin) {
                        if let Some(end) = &event.effective_at { boundary(end); }
                    }
                }
                deps.insert(target);
            }
            let Some(plan) = BookPlan::resolve(view, origin, row, at, true, None) else { continue };
            let relevant = match &plan.binding {
                Ok(Some(mirror)) => mirror.canonical_listing == authority,
                Ok(None) => id == &authority,
                Err(_) => false,
            };
            if relevant {
                let in_scope = id == listing || index.books.contains_key(&(origin.to_owned(), key.clone()))
                    || resting.iter().any(|row| &row.listing == id);
                candidates.push(Candidate { plan, in_scope });
            }
        }
        if !candidates.iter().any(|row| row.plan.agreement == *listing) {
            return Err("liquidity_listing_unavailable".into());
        }
        let depth = view.bind_depth(origin, listing, &names, deps, sources);
        let validity = CustodyBinding::subscribe([&venue, &depth].into_iter());
        let relevant = |venue: &str, id: &Agreement| venue == origin && names.contains_key(&scoped_key(id.id()));
        let consumed = index.consumed.iter()
            .filter(|(native, _)| relevant(&native.origin, &native.listing))
            .map(|(native, holds)| (native.clone(), holds.clone())).collect();
        let mut outstanding = BTreeMap::new();
        for key in &index.outstanding {
            if !view.open_reserves().contains_key(key) {
                return Err(failure(ReservationBindingError {
                    reservation: key.clone(), use_index: None,
                    reason: ReservationBindingReason::ClosureEvidenceMissing,
                }));
            }
            let row = &view.liquidity_reservations()[key];
            // Integrity is ledger-wide even though only relevant uses need
            // rebinding against the exercise cell.
            let mut affects_book = false;
            for (i, usage) in row.uses.iter().enumerate() {
                if let Some(reason) = usage.invalid_reason(key) {
                    return Err(failure(ReservationBindingError {
                        reservation: key.clone(), use_index: Some(i), reason,
                    }));
                }
                affects_book |= relevant(&usage.native.origin, &usage.native.listing)
                    || (usage.resource.origin == origin && usage.resource.canonical_listing == authority);
            }
            if affects_book {
                outstanding.insert(key.clone(), row.clone());
            }
        }
        Ok(Self {
            origin: origin.to_owned(), authority, candidates, consumed, outstanding,
            resting, validity, integrity, from: at.clone(), until,
        })
    }

    pub fn current(&self) -> bool {
        self.integrity.complete() && self.validity.current()
    }

    /// Signal receipt-driven withdrawals. The clock still requires [`Self::valid_at`].
    pub fn on_invalidate(&self, dirty: &Arc<std::sync::atomic::AtomicBool>) {
        self.integrity.on_retry(dirty);
        self.validity.on_invalidate(dirty);
    }

    /// Weak, enqueue-only subscription. A stale proof signals immediately.
    pub fn notify(&self, listener: &std::sync::Arc<dyn Fn() + Send + Sync>) {
        self.integrity.notify(listener);
        self.validity.notify(listener);
    }

    pub fn valid_at(&self, at: &UtcInstant) -> bool {
        self.current() && at.starts_at_or_after(&self.from)
            && self.until.as_ref().is_none_or(|until| at.strictly_before(until))
    }

    /// Supply only reservations sequenced after the bound fold, as for
    /// [`reserved_uses_with_extra`]. Recheck validity at commit.
    pub fn exercise(
        &self, market: &Market, at: &UtcInstant, extra: &[(ReserveKey, &RecordedLiquidityReservation)],
    ) -> Result<(LiquidityInventory, Vec<RouteUse>), String> {
        if !self.valid_at(at) {
            return Err("liquidity_binding_changed".into());
        }
        if market.book(&self.origin, &self.authority).is_none() {
            return Err("liquidity_authority_missing".into());
        }
        let candidates = self.candidates.iter().filter(|row| row.in_scope ||
            extra.iter().any(|(_, pending)| pending.uses.iter().any(|usage|
                usage.native.origin == self.origin && usage.native.listing == row.plan.agreement)))
            .map(|row| &row.plan);
        let inventory = LiquidityInventory::assemble(
            market, None, LiquidityInventory::default(), [(self.origin.clone(), true, candidates)],
        );
        let held = rebind_rows(
            &inventory, extra, &self.consumed,
            self.outstanding.iter().map(|(key, row)| (key, Some(row))),
            |key| self.outstanding.contains_key(key),
            self.resting.iter().cloned(),
        ).map_err(failure)?;
        if !self.current() {
            return Err("liquidity_binding_changed".into());
        }
        Ok((inventory, held))
    }
}
