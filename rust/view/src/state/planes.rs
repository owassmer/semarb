//! Recompose a decision checkpoint without replaying either publisher from inception.
//! The owner of each retained field is explicit. Adding a field to View requires choosing
//! its source here as well as its checkpoint representation.

use super::{record_cut, CashLaw, Key, PayoutFix, PositionLaw, Stamp, View};
use crate::event::{declaration_key, scoped_key};
use std::collections::{BTreeMap, BTreeSet};

/// A settlement report can give the first final price, and a public crawl can refine
/// or contradict it. Neither plane's last value determines that ordered result, nor
/// does the first final determine the digest of the *last* declaration. Retain just
/// this intersection in the decision attachment, bound to the same two heads.
#[derive(Default)]
pub struct JointOutcomes {
    held: BTreeMap<Key, (PayoutFix, [u8; 32])>,
}
crate::encoding::record!(JointOutcomes { held });

impl JointOutcomes {
    /// The held outcomes of two plane states opened at one frontier by a reader whose own
    /// outcomes (`carried`) stand at receipt `since`, before it. A held listing that neither plane
    /// determined again at or after `since` keeps its carried outcome. Any other takes the planes'
    /// joint determination as the joined fold reaches it: a final over a preliminary, the first
    /// final of two, disputed where two finals differ, the later of two preliminaries. Where the
    /// planes hold different last determination statements of the listing, which came last is in
    /// neither state: the plane whose statement changed its determination later gives it, and
    /// the second value counts those chosen so.
    pub fn across(
        catalog: &View,
        custody: &View,
        carried: &Self,
        since: u64,
    ) -> Result<(Self, u64), &'static str> {
        let pinned: BTreeSet<&Key> = catalog.retirement.pins().chain(custody.retirement.pins()).collect();
        let mut held = BTreeMap::new();
        let mut unordered = 0;
        for key in pinned {
            let (ours, theirs) = (catalog.payout_fixes.get(key), custody.payout_fixes.get(key));
            let since_carried = |fix: Option<&PayoutFix>| {
                fix.is_some_and(|fix| record_cut(&fix.record).is_none_or(|cut| cut >= since))
            };
            if !since_carried(ours) && !since_carried(theirs) {
                if let Some(outcome) = carried.held.get(key) {
                    held.insert(key.clone(), outcome.clone());
                    continue;
                }
            }
            let fix = match (ours, theirs) {
                (None, None) => continue,
                (Some(one), None) | (None, Some(one)) => one.clone(),
                (Some(a), Some(b)) => joint_fix(a, b)?,
            };
            let entity = declaration_key(b'D', fix.listing.id());
            let changed = |fix: Option<&PayoutFix>| fix.and_then(|fix| record_cut(&fix.record));
            let digest = match (catalog.declared.get(&entity), custody.declared.get(&entity)) {
                (Some(a), Some(b)) if a != b => {
                    unordered += 1;
                    if changed(theirs) > changed(ours) { *b } else { *a }
                }
                (Some(one), _) | (None, Some(one)) => *one,
                (None, None) => return Err("missing outcome declaration"),
            };
            held.insert(key.clone(), (fix, digest));
        }
        Ok((Self { held }, unordered))
    }
}

/// One listing's determination from both planes, as the joined fold reaches it in receipt order.
fn joint_fix(a: &PayoutFix, b: &PayoutFix) -> Result<PayoutFix, &'static str> {
    let at = |fix: &PayoutFix| record_cut(&fix.record).ok_or("a determination's receipt is not a cut");
    let (first, second) = if at(a)? <= at(b)? { (a, b) } else { (b, a) };
    Ok(match (first.preliminary, second.preliminary) {
        (false, false) => {
            let mut fix = first.clone();
            fix.disputed |= second.disputed || first.value != second.value || first.unit != second.unit;
            fix
        }
        (false, true) => first.clone(),
        (true, false) | (true, true) => second.clone(),
    })
}

impl View {
    /// Enumerate only the held keys. The public archive of past settlements can
    /// be much larger than the set ever named by custody.
    pub fn joint_outcomes(&self) -> Result<JointOutcomes, &'static str> {
        let mut held = BTreeMap::new();
        for key in self.retirement.pins() {
            if let Some(fix) = self.payout_fixes.get(key) {
                let entity = declaration_key(b'D', fix.listing.id());
                let digest = self
                    .declared
                    .get(&entity)
                    .ok_or("missing outcome declaration")?;
                held.insert(key.clone(), (fix.clone(), *digest));
            }
        }
        Ok(JointOutcomes { held })
    }

    /// Both states are authenticated at the same exclusive receipt frontier. A sparse
    /// publisher's last actual step may precede that frontier. The reader supplies the
    /// per-plane hashes and restores the market cursor separately.
    pub fn from_planes(
        mut catalog: Self,
        custody: Self,
        outcomes: JointOutcomes,
    ) -> Result<Self, &'static str> {
        if !catalog.retirement.projects_catalog() || catalog.custody_only || !custody.custody_only {
            return Err("wrong checkpoint planes");
        }
        if catalog.session_start != custody.session_start
            || catalog.word != custody.word
            || catalog.pinned != custody.pinned
        {
            return Err("incompatible session, authority or catalog pins");
        }
        if !catalog.accounts.is_empty()
            || !catalog.account_positions.is_empty()
            || !catalog.open_reserves.is_empty()
            || !catalog.account_evidence_lineages.is_empty()
        {
            return Err("private evidence in the catalog checkpoint");
        }
        let last_stamp = match (catalog.last_stamp, custody.last_stamp) {
            (Some(a), Some(b)) => Some(Stamp {
                wall_ns: a.wall_ns.max(b.wall_ns),
                monotonic_ns: a.monotonic_ns.max(b.monotonic_ns),
            }),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        catalog.retirement.join_pins(custody.retirement)?;
        for key in catalog.retirement.pins() {
            if (catalog.payout_fixes.contains_key(key) || custody.payout_fixes.contains_key(key))
                && !outcomes.held.contains_key(key)
            {
                return Err("missing held determination");
            }
        }
        for (key, (fix, digest)) in outcomes.held {
            if scoped_key(fix.listing.id()) != key
                || !catalog.is_pinned(&fix.listing)
                || !(catalog.payout_fixes.contains_key(&key)
                    || custody.payout_fixes.contains_key(&key))
            {
                return Err("unlinked held determination");
            }
            catalog
                .declared
                .insert(declaration_key(b'D', fix.listing.id()), digest);
            catalog.payout_fixes.insert(key, fix);
        }
        let mut source_lineages = catalog.source_lineages;
        // Preserve any legacy custody-plane-only documentary sources (e.g. historical
        // `order-cancellation` responses recorded via `SourceServed` before the switch to
        // `AccountSourceServed`) so `View::from_planes` never drops retained cancel proofs and
        // falsely retracts zero-fill capital releases after a jump/restart.
        for (k, v) in custody.source_lineages {
            source_lineages.entry(k).or_insert(v);
        }
        let mut joined = Self {
            cut: catalog.cut.max(custody.cut),
            last_stamp,
            session_start: catalog.session_start,
            word: catalog.word,
            decision_receipt: custody.decision_receipt,
            declared: catalog.declared,
            names: catalog.names,
            listings: catalog.listings,
            listing_codes: catalog.listing_codes,
            agreements: catalog.agreements,
            venue_terms: catalog.venue_terms,
            structural_venue_terms: catalog.structural_venue_terms,
            venue_term_records: catalog.venue_term_records,
            origin_epoch: catalog.origin_epoch,
            maintenance_active: catalog.maintenance_active,
            payout_fixes: catalog.payout_fixes,
            official_releases: catalog.official_releases,
            observations: catalog.observations,
            lifecycle_signals: catalog.lifecycle_signals,
            clock_truths: catalog.clock_truths,
            source_lineages,
            forecasts: catalog.forecasts,
            retirement: catalog.retirement,
            pinned: catalog.pinned,
            open_sets: catalog.open_sets,
            account_terms: custody.account_terms,
            account_lifecycles: custody.account_lifecycles,
            keeper_reports: custody.keeper_reports,
            rfqs: custody.rfqs,
            quotes: custody.quotes,
            liquidity_reservations: custody.liquidity_reservations,
            liquidity_reservation_conflicts: custody.liquidity_reservation_conflicts,
            liquidity_dispatches: custody.liquidity_dispatches,
            accounts: custody.accounts,
            account_positions: custody.account_positions,
            account_evidence_lineages: custody.account_evidence_lineages,
            open_reserves: custody.open_reserves,
            order_posting_closures: custody.order_posting_closures,
            recoveries: custody.recoveries,
            order_id_to_client: custody.order_id_to_client,
            order_addresses: custody.order_addresses,
            released_zero_fill_reserves: custody.released_zero_fill_reserves,
            committed_filled_loss: custody.committed_filled_loss,
            history_revisions: custody.history_revisions,
            account_changes: custody.account_changes,
            // Exactly as on decoding a checkpoint, initialize derived state from the
            // complete input. No index or outstanding proof from either publisher is valid.
            reservation_index: Default::default(),
            funding_index: Default::default(),
            bindings: Default::default(),
            adoption: Default::default(),
            reserve_notices: Default::default(),
            deliveries: Default::default(),
            depth_events: Default::default(),
            cash_readers: Default::default(),
            term_changes: Default::default(),
            rfq_deadlines: Default::default(),
            structural_terms_cache: Default::default(),
            reward_specs_cache: Default::default(),
            semantic_declared: Default::default(),
            custody_only: false,
        };
        if let Some(stamp) = joined.last_stamp {
            joined.evict_expired_rfqs(stamp.wall_ns);
        }
        // A recorded charge can resolve by native code to terms that had not
        // reached custody yet. Reconstruct its exact readers in the joined view,
        // including settlements, before permitting the next incremental step.
        for key in joined.accounts.keys().cloned().collect::<Vec<_>>() {
            let ledger = &joined.accounts[&key];
            let mut law = CashLaw::derive(&joined, ledger);
            law.derived = ledger.law.derived;
            law.changed.clear();
            joined.accounts.get_mut(&key).expect("held ledger").law = law;
        }
        for key in joined.account_positions.keys().cloned().collect::<Vec<_>>() {
            let ledger = &joined.account_positions[&key];
            let mut law = PositionLaw::derive(&joined, &key.0, &key.1, ledger);
            law.derived = ledger.law.derived;
            law.resettle(&joined, &key.0, ledger);
            joined
                .account_positions
                .get_mut(&key)
                .expect("held position ledger")
                .law = law;
        }
        Ok(joined)
    }
}
