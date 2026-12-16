//! Only outstanding reservations require quantity binding. A discharged
//! fill still blocks reuse of its native observation through its release cut.
use super::*;
use crate::liquidity::{NativeRouteKey, RecordedLiquidityReservation};

#[derive(Clone, Default)]
pub(crate) struct Index {
    invitations: BTreeMap<(String, String), BTreeSet<ReserveKey>>,
    pub(crate) books: BTreeMap<(String, Key), Agreement>,
    pub(crate) outstanding: BTreeSet<ReserveKey>,
    released: BTreeMap<ReserveKey, u64>,
    pub(crate) consumed: BTreeMap<NativeRouteKey, BTreeSet<(u64, ReserveKey)>>,
}

impl Index {
    pub(super) fn record(&mut self, row: &RecordedLiquidityReservation) {
        for usage in &row.uses {
            let native = &usage.native;
            self.books
                .entry((native.origin.clone(), scoped_key(native.listing.id())))
                .or_insert_with(|| native.listing.clone());
        }
    }

    fn classify(
        &mut self,
        key: &ReserveKey,
        row: &RecordedLiquidityReservation,
        refused: bool,
        release: Option<(u64, bool)>,
    ) -> bool {
        self.classify_depth(key, row, refused, release);
        let Some(id) = &row.solicitation else { return false };
        let claims = self.invitations.entry((key.0.clone(), id.clone())).or_default();
        let free = claims.is_empty();
        if refused {
            claims.remove(key);
        } else {
            claims.insert(key.clone());
        }
        free != claims.is_empty()
    }

    fn classify_depth(
        &mut self,
        key: &ReserveKey,
        row: &RecordedLiquidityReservation,
        refused: bool,
        release: Option<(u64, bool)>,
    ) {
        if let Some(at) = self.released.remove(key) {
            for usage in &row.uses {
                let native = &usage.native;
                if let Some(holds) = self.consumed.get_mut(native) {
                    holds.remove(&(at, key.clone()));
                    if holds.is_empty() {
                        self.consumed.remove(native);
                    }
                }
            }
        }
        self.outstanding.remove(key);
        if refused {
            return;
        }
        let Some((at, traded)) = release else {
            // Includes missing closure evidence. Rebinding must still refuse it.
            self.outstanding.insert(key.clone());
            return;
        };
        if traded && !row.uses.is_empty() {
            self.released.insert(key.clone(), at);
            for usage in &row.uses {
                self.consumed
                    .entry(usage.native.clone())
                    .or_default()
                    .insert((at, key.clone()));
            }
        }
    }
}

impl View {
    pub(crate) fn reservation_index(&self) -> &Index {
        self.reservation_index.get_or_init(|| {
            let mut index = Index::default();
            for (key, row) in &self.liquidity_reservations {
                index.record(row);
                index.classify(
                    key,
                    row,
                    row.definitively_refused(self, key),
                    self.release_evidence(key),
                );
            }
            index
        })
    }

    fn release_evidence(&self, key: &ReserveKey) -> Option<(u64, bool)> {
        if self.open_reserves.contains_key(key) {
            return None;
        }
        self.capital_release(key)
            .map(|release| (release.at, !release.cash.trades.is_empty()))
    }

    pub(crate) fn missing_reservation(&self, key: &ReserveKey, reserve: &Reserve) -> bool {
        reserve.original_debit.is_positive() && !self.held_order(key)
            && !self.liquidity_reservations.contains_key(key)
    }

    pub(super) fn refresh_reservation(&mut self, key: &ReserveKey) {
        if self.reservation_index.get().is_some() {
            self.classify_reservation(key, self.release_evidence(key));
        }
    }

    pub(crate) fn classify_reservation(&mut self, key: &ReserveKey, release: Option<(u64, bool)>) {
        let Some(row) = self.liquidity_reservations.get(key) else {
            return;
        };
        let refused = row.definitively_refused(self, key);
        let outstanding = !refused && release.is_none();
        if outstanding && row.uses.iter().any(|usage| usage.invalid_reason(key).is_some()) {
            self.bindings.depth_changed();
        }
        for usage in &row.uses {
            self.bindings.book_changed(&usage.native.origin, &usage.native.listing);
            self.bindings.book_changed(&usage.resource.origin, &usage.resource.canonical_listing);
        }
        if let Some(index) = self.reservation_index.get_mut() {
            if index.classify(key, row, refused, release) {
                let id = row.solicitation.as_deref().expect("invitation changed");
                for account in self.bindings.tender_readers(&key.0, id) {
                    self.funding_index.account_changed(&key.0, account);
                }
            }
        }
        // A closed reserve needs a disposition. Restore availability only
        // after every affected native and shared book has been withdrawn.
        self.bindings.depth_gap(key, outstanding && !self.open_reserves.contains_key(key));
    }

    /// An invitation is exclusive across accounts. Only definitive refusal
    /// releases it. A conflicting later dispatch can reinstate the claim.
    pub fn solicitation_committed(&self, origin: &str, id: &str) -> bool {
        self.reservation_index().invitations.get(&(origin.to_owned(), id.to_owned()))
            .is_some_and(|claims| !claims.is_empty())
    }
}
