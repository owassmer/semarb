//! The conservation law's standing state for one cash ledger (ACCEPTANCE B2).
//!
//! The law is a state and its steps. The state is where the account opened, the postings that
//! came after the opening, and how far the statements since have been explained
//! (`exact::conservation::Explained`). A statement received steps it by the postings since the
//! last one ([`CashLaw::statement_received`]); a posting received is placed against the opening
//! and waits for the next statement ([`CashLaw::posting_received`]). A step reads the state and
//! the one record received: its cost does not grow with the account's history.
//!
//! [`CashLaw::derive`] states the same law over the whole ledger. It is what the state is where
//! a record changes what an earlier placement read (a posting restated, an order found to be the
//! desk's, the clock bound, custody), and what every step is held equal to under
//! `debug_assertions`, on every account event of every fold the tests run.
use std::collections::{BTreeMap, BTreeSet};

use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{
    conservation_admits, explained_from, explained_posting, explained_statement, Coordinate,
};
use exact::num::Q;

use super::{
    place_bounded, AccountKey, AccountLedger, ClockBound, ClockBounds, Key, Placement, PoolCause, Stated,
    Unexplained, View,
};

/// How many of each record the state has read. A count the ledger has moved past says a record
/// arrived that no step took, and the state is then derived, never read as it stands.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Seen {
    pub postings: usize,
    pub statements: usize,
    pub fee_inputs: usize,
    pub posting_inputs: usize,
    pub posting_terms: usize,
    pub execution_postings: usize,
    pub occurrences: usize,
    pub published_posting_terms: usize,
    pub settlement_claims: usize,
    pub separate_commissions: usize,
    pub fills: usize,
}

impl Seen {
    pub(super) fn of(ledger: &AccountLedger) -> Self {
        Self {
            postings: ledger.postings.len(),
            statements: ledger.cash_attestations.len(),
            fee_inputs: ledger.order_fee_inputs.len(),
            posting_inputs: ledger.posting_inputs.len(),
            posting_terms: ledger.posting_terms.len(),
            execution_postings: ledger.execution_postings.len(),
            occurrences: ledger.occurrences.len(),
            published_posting_terms: ledger.published_posting_terms.len(),
            settlement_claims: ledger.settlement_claims.len(),
            separate_commissions: ledger.separate_commissions.len(),
            fills: ledger.fills.len(),
        }
    }
}

/// Stepped per-posting term and uniqueness check state for one posting in [`CashLaw::after`].
#[derive(Clone, Default, PartialEq, Eq)]
pub struct CheckedPosting {
    /// Uniqueness keys `(occurrence_id, term_id)` contributed by this posting (0, 1, or 2).
    pub keys: Vec<(u64, u64)>,
    /// True if `desk_fee_key` returned `Err` for this desk-submitted fee posting.
    pub key_failed: bool,
    /// True if `check_recorded_posting` was not admitted (`!conservation_admits`).
    pub term_failed: bool,
    /// Reverse-index dependencies for $O(1)$ incremental refresh on arriving records.
    pub order_id: Option<String>,
    pub trade_id: Option<String>,
    pub occurrence_ids: Vec<u64>,
    pub term_id: Option<u64>,
    pub agreements: Vec<Key>,
    pub code: Option<Vec<u8>>,
}

/// Catalog coordinates read by post-opening charges. Listing resolution
/// also reads by native code, including a code with no current listing.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Dependency {
    Agreement(Key),
    Code(Vec<u8>),
}

#[derive(Clone, Default)]
pub(super) struct Readers(BTreeMap<Dependency, BTreeSet<AccountKey>>);

impl Readers {
    pub(super) fn at(view: &View) -> Self {
        let mut index = Self::default();
        for (key, ledger) in &view.accounts {
            for dependency in ledger.law.dependencies() {
                index.0.entry(dependency).or_default().insert(key.clone());
            }
        }
        index
    }

    pub(super) fn matching(&self, agreement: &Key, code: Option<&[u8]>) -> Vec<AccountKey> {
        let by_key = self.0.get(&Dependency::Agreement(agreement.clone()));
        let by_code = code.and_then(|c| self.0.get(&Dependency::Code(c.to_vec())));
        match (by_key, by_code) {
            (Some(a), Some(b)) => a.union(b).cloned().collect(),
            (Some(accounts), None) | (None, Some(accounts)) => accounts.iter().cloned().collect(),
            (None, None) => Vec::new(),
        }
    }

    pub(super) fn update(&mut self, key: &AccountKey, law: &mut CashLaw) {
        for dependency in std::mem::take(&mut law.changed) {
            let reads = match &dependency {
                Dependency::Agreement(id) => law.by_agreement.contains_key(id),
                Dependency::Code(code) => law.by_code.contains_key(code),
            };
            if reads {
                self.0.entry(dependency).or_default().insert(key.clone());
            } else if let Some(accounts) = self.0.get_mut(&dependency) {
                accounts.remove(key);
                if accounts.is_empty() {
                    self.0.remove(&dependency);
                }
            }
        }
    }
}

/// The law's state for one cash ledger.
#[derive(Clone, Default)]
pub struct CashLaw {
    pub(super) changed: BTreeSet<Dependency>,
    pub(super) seen: Seen,
    /// A record the state read was restated or withdrawn: nothing below is read until derived.
    pub(super) stale: bool,
    /// Whether `ledger.conflicts` was non-empty when the state last checked posting terms.
    pub(super) has_conflicts: bool,
    /// Where custody of the origin began, as the state read it.
    pub(super) custody: Option<u64>,
    /// The clock bound the placements that read one were made under.
    pub(super) clock: Option<ClockBound>,
    pub(super) clock_read: bool,
    /// Whether each order a posting names was the desk's when the state last read it.
    pub(super) orders: BTreeMap<String, bool>,
    /// The postings of orders the desk sent.
    pub own: BTreeSet<String>,
    /// Every posting, by the cut it was received at: a statement with no instant of its own
    /// reflects every posting received before it, so only those after it are read against it.
    pub(super) received: BTreeSet<(u64, String)>,
    /// The first statement of total cash received at or after custody began.
    pub(super) first: Option<u64>,
    /// The account's opening: the first statement since custody began that places every posting.
    pub opening: Option<u64>,
    /// The postings after the opening, by the cut each was received at.
    pub(super) after: BTreeSet<(u64, String)>,
    /// The last statement after the opening that the postings explained, and its total (the
    /// opening's, before any).
    pub(super) through: Option<u64>,
    pub(super) explained: Option<Q>,
    /// The first statement since the last explained one that the postings do not explain: the
    /// account is pending from there until a later statement is explained.
    pub(super) stopped: Option<u64>,
    /// The last statement after the opening the walk read.
    pub(super) last: Option<u64>,
    /// The total the venue states now, where the postings received before it did not explain it
    /// when it was first stated: it stands until the venue states another.
    pub(super) figure: Option<CashFigure>,
    /// Every total stated after the opening that the postings never explained while it stood:
    /// the cut each was first stated at. A later explained total re-establishes the account;
    /// these stay named.
    pub never: BTreeSet<u64>,
    /// Stepped term and uniqueness verdict for every posting in `after`.
    pub(super) checked: BTreeMap<String, CheckedPosting>,
    /// Multiplicity of each `(occurrence_id, term_id)` application key across `checked`.
    pub(super) key_counts: BTreeMap<(u64, u64), u64>,
    /// Distinct keys in `key_counts` with count >= 2 (`O(1)` uniqueness verdict).
    pub(super) duplicate_keys: u64,
    /// Postings in `after` whose `desk_fee_key` returned `Err`.
    pub(super) key_failures: BTreeSet<String>,
    /// Postings in `after` whose `check_recorded_posting` was not admitted.
    pub(super) term_failures: BTreeSet<String>,
    /// Reverse indexes from dependencies to postings in `after`.
    pub(super) by_order: BTreeMap<String, BTreeSet<String>>,
    pub(super) by_trade: BTreeMap<String, BTreeSet<String>>,
    pub(super) by_occurrence: BTreeMap<u64, BTreeSet<String>>,
    pub(super) by_term: BTreeMap<u64, BTreeSet<String>>,
    pub(super) by_agreement: BTreeMap<Key, BTreeSet<String>>,
    pub(super) by_code: BTreeMap<Vec<u8>, BTreeSet<String>>,
    /// Count of settlement claims with `applied_cash.is_none()` that the opening does not
    /// reflect: placed against it as a posting is, by receipt and the venue's instant.
    pub(super) unapplied_claims: u64,
    /// How many times the fold derived this state over the ledger because a step did not
    /// decide it. Its growth against the account's records is the law's cost.
    pub derived: u64,
}

/// A total the postings received before it did not explain: where it began to stand, the
/// statement before it, the total, and that total less what the postings gave.
#[derive(Clone, PartialEq, Eq)]
pub struct CashFigure {
    pub start: u64,
    pub back_to: u64,
    pub total: Q,
    pub short: Q,
}

fn stated(cut: u64, ledger: &AccountLedger) -> Option<Stated<'_>> {
    let attested = ledger.cash_attestations.get(&cut)?;
    Some(Stated {
        cut,
        received_wall_ns: attested.received_wall_ns,
        as_of: attested.as_of.as_ref(),
    })
}

impl CashLaw {
    /// The state reads the ledger as it stands, under this custody and clock bound.
    pub(super) fn current(
        &self,
        ledger: &AccountLedger,
        custody: Option<u64>,
        clock: Option<ClockBound>,
    ) -> bool {
        !self.stale
            && self.has_conflicts == !ledger.conflicts.is_empty()
            && self.seen == Seen::of(ledger)
            && self.custody == custody
            && (!self.clock_read || self.clock == clock)
    }

    /// What the law holds: the opening, the postings after it, where the walk stands, and the
    /// stepped per-posting term and uniqueness verdicts. Two states that agree here give every
    /// reader the same answer.
    pub(super) fn same(&self, other: &Self) -> bool {
        self.has_conflicts == other.has_conflicts
            && self.custody == other.custody
            && self.own == other.own
            && self.received == other.received
            && self.first == other.first
            && self.opening == other.opening
            && self.after == other.after
            && self.through == other.through
            && self.explained == other.explained
            && self.stopped == other.stopped
            && self.figure == other.figure
            && self.never == other.never
            && self.key_counts == other.key_counts
            && self.duplicate_keys == other.duplicate_keys
            && self.key_failures == other.key_failures
            && self.term_failures == other.term_failures
            && self.unapplied_claims == other.unapplied_claims
            && self.checked.len() == other.checked.len()
            && self.checked.iter().all(|(id, entry)| {
                other.checked.get(id).is_some_and(|rhs| {
                    entry.keys == rhs.keys
                        && entry.key_failed == rhs.key_failed
                        && entry.term_failed == rhs.term_failed
                })
            })
    }

    fn desk(&mut self, view: &View, ledger: &AccountLedger, id: &str) -> bool {
        match ledger.posting_order_id(id) {
            Some(order) => match self.orders.get(order) {
                Some(desk) => *desk,
                None => {
                    let desk = view.desk_submitted(ledger, order);
                    self.orders.insert(order.to_owned(), desk);
                    desk
                }
            },
            None => false,
        }
    }

    fn place(
        &mut self,
        ledger: &AccountLedger,
        id: &str,
        own: bool,
        at: &Stated<'_>,
        clock: Option<ClockBound>,
    ) -> Option<Placement> {
        self.place_bounded(ledger, id, own, at, clock, &ClockBounds::of(at, clock))
    }

    fn place_bounded(
        &mut self,
        ledger: &AccountLedger,
        id: &str,
        own: bool,
        at: &Stated<'_>,
        clock: Option<ClockBound>,
        bounds: &ClockBounds,
    ) -> Option<Placement> {
        let posting = ledger.postings.get(id)?;
        let (placement, read) = place_bounded(
            &super::Placeable {
                cut: posting.cut,
                booked: posting.effective_at.as_ref(),
                own,
            },
            at,
            bounds,
        );
        if read {
            self.clock_read = true;
            self.clock = clock;
        }
        Some(placement)
    }

    /// The law over the whole ledger: every posting's order read, the opening found among the
    /// statements since custody began, the postings after it, and every statement since walked.
    pub(super) fn derive(view: &View, ledger: &AccountLedger) -> Self {
        let (custody, clock) = view.law_basis(&ledger.origin);
        let mut law = Self {
            seen: Seen::of(ledger),
            has_conflicts: !ledger.conflicts.is_empty(),
            custody,
            ..Self::default()
        };
        for (id, posting) in &ledger.postings {
            law.received.insert((posting.cut, id.clone()));
            if law.desk(view, ledger, id) {
                law.own.insert(id.clone());
            }
        }
        let Some(custody) = custody else {
            return law;
        };
        law.first = ledger
            .cash_attestations
            .range(custody..)
            .next()
            .map(|(cut, _)| *cut);
        'statements: for cut in ledger.cash_attestations.range(custody..).map(|(cut, _)| *cut) {
            let Some(at) = stated(cut, ledger) else {
                continue;
            };
            let bounds = ClockBounds::of(&at, clock);
            for (id, posting) in &ledger.postings {
                let own = law.own.contains(id);
                if !posting.amount.is_zero()
                    && law.place_bounded(ledger, id, own, &at, clock, &bounds)
                        == Some(Placement::Unplaced)
                {
                    continue 'statements;
                }
            }
            law.opening = Some(cut);
            break;
        }
        let Some(opening) = law.opening else {
            return law;
        };
        let Some(at) = stated(opening, ledger) else {
            return law;
        };
        let bounds = ClockBounds::of(&at, clock);
        for (id, posting) in &ledger.postings {
            let own = law.own.contains(id);
            if law.place_bounded(ledger, id, own, &at, clock, &bounds) == Some(Placement::After) {
                law.after.insert((posting.cut, id.clone()));
            }
        }
        law.explained = ledger
            .cash_attestations
            .get(&opening)
            .map(|attested| attested.total_cash.clone());
        let later: Vec<u64> = match opening.checked_add(1) {
            Some(next) => ledger
                .cash_attestations
                .range(next..)
                .map(|(cut, _)| *cut)
                .collect(),
            None => Vec::new(),
        };
        for cut in later {
            law.walk(ledger, cut);
        }
        law.refresh_all_terms(view, ledger);
        law
    }

    fn dependencies(&self) -> impl Iterator<Item = Dependency> + '_ {
        self.by_agreement.keys().cloned().map(Dependency::Agreement)
            .chain(self.by_code.keys().cloned().map(Dependency::Code))
    }

    pub(super) fn replace(&mut self, mut next: Self) {
        next.changed.append(&mut self.changed);
        next.changed.extend(self.dependencies());
        *self = next;
    }

    fn uncheck_posting(&mut self, id: &str) {
        let Some(old) = self.checked.remove(id) else {
            return;
        };
        for key in &old.keys {
            if let Some(count) = self.key_counts.get_mut(key) {
                if *count == 2 && self.duplicate_keys > 0 {
                    self.duplicate_keys -= 1;
                }
                if *count <= 1 {
                    self.key_counts.remove(key);
                } else {
                    *count -= 1;
                }
            }
        }
        self.key_failures.remove(id);
        self.term_failures.remove(id);
        let drop_id = |map: &mut BTreeMap<String, BTreeSet<String>>, k: &str| {
            if let Some(set) = map.get_mut(k) {
                set.remove(id);
                if set.is_empty() {
                    map.remove(k);
                }
            }
        };
        if let Some(order) = &old.order_id {
            drop_id(&mut self.by_order, order);
        }
        if let Some(trade) = &old.trade_id {
            drop_id(&mut self.by_trade, trade);
        }
        for occ in &old.occurrence_ids {
            if let Some(set) = self.by_occurrence.get_mut(occ) {
                set.remove(id);
                if set.is_empty() {
                    self.by_occurrence.remove(occ);
                }
            }
        }
        if let Some(term) = old.term_id {
            if let Some(set) = self.by_term.get_mut(&term) {
                set.remove(id);
                if set.is_empty() {
                    self.by_term.remove(&term);
                }
            }
        }
        for agreement in &old.agreements {
            if let Some(set) = self.by_agreement.get_mut(agreement) {
                set.remove(id);
                if set.is_empty() {
                    self.by_agreement.remove(agreement);
                    self.changed.insert(Dependency::Agreement(agreement.clone()));
                }
            }
        }
        if let Some(code) = &old.code {
            if let Some(set) = self.by_code.get_mut(code) {
                set.remove(id);
                if set.is_empty() {
                    self.by_code.remove(code);
                    self.changed.insert(Dependency::Code(code.clone()));
                }
            }
        }
    }

    pub(super) fn refresh_posting(&mut self, view: &View, ledger: &AccountLedger, id: &str) {
        self.uncheck_posting(id);
        let Some(posting) = ledger.postings.get(id) else {
            return;
        };
        if !self.after.contains(&(posting.cut, id.to_owned())) {
            return;
        }
        let mut keys = Vec::new();
        let mut key_failed = false;
        if let Some(evidence) = ledger.posting_terms.get(id) {
            keys.push((evidence.occurrence_id, evidence.term_id));
        }
        if ledger.order_fee_inputs.contains_key(id) && self.own.contains(id) {
            match view.desk_fee_key(ledger, id) {
                Ok(key) => keys.push((key.occurrence_id, key.term_id)),
                Err(_) => key_failed = true,
            }
        }
        let term_failed =
            !conservation_admits(&view.check_recorded_posting(ledger, id, &posting.amount));

        let order_id = ledger
            .order_fee_inputs
            .get(id)
            .map(|inputs| inputs.order_id.clone())
            .or_else(|| ledger.posting_order_id(id).map(str::to_owned));
        let trade_id = ledger
            .order_fee_inputs
            .get(id)
            .map(|inputs| inputs.record_id.clone())
            .or_else(|| {
                ledger
                    .execution_postings
                    .get(id)
                    .map(|(_, trade)| trade.clone())
            });
        let mut occurrence_ids = Vec::new();
        let mut push_occ = |occ: u64| {
            if !occurrence_ids.contains(&occ) {
                occurrence_ids.push(occ);
            }
        };
        if let Some(evidence) = ledger.posting_terms.get(id) {
            push_occ(evidence.occurrence_id);
        }
        if let Some(inputs) = ledger.order_fee_inputs.get(id) {
            push_occ(inputs.occurrence_id);
        }
        if let Some(inputs) = ledger.posting_inputs.get(id) {
            push_occ(inputs.occurrence_id);
        }
        let term_id = ledger.posting_terms.get(id).map(|evidence| evidence.term_id);
        let mut agreements = Vec::new();
        let mut push_lineage = |agreement: &exact::name::Agreement| {
            for k in view.agreement_lineage_keys(agreement) {
                if !agreements.contains(&k) {
                    agreements.push(k);
                }
            }
        };
        if let Some(inputs) = ledger.posting_inputs.get(id) {
            push_lineage(&inputs.listing);
        }
        let code = ledger.order_fee_inputs.get(id).map(|inputs| {
            push_lineage(&inputs.listing);
            let raw_code = inputs.listing.id().code();
            if let Ok(code_str) = std::str::from_utf8(raw_code) {
                if let Some(resolved) = view.resolved_listing_by_code(&ledger.origin, code_str) {
                    push_lineage(&resolved.agreement);
                }
            }
            raw_code.to_vec()
        });

        for key in &keys {
            let entry = self.key_counts.entry(*key).or_insert(0);
            *entry += 1;
            if *entry == 2 {
                self.duplicate_keys += 1;
            }
        }
        if key_failed {
            self.key_failures.insert(id.to_owned());
        }
        if term_failed {
            self.term_failures.insert(id.to_owned());
        }
        if let Some(order) = &order_id {
            self.by_order
                .entry(order.clone())
                .or_default()
                .insert(id.to_owned());
        }
        if let Some(trade) = &trade_id {
            self.by_trade
                .entry(trade.clone())
                .or_default()
                .insert(id.to_owned());
        }
        for occ in &occurrence_ids {
            self.by_occurrence
                .entry(*occ)
                .or_default()
                .insert(id.to_owned());
        }
        if let Some(term) = term_id {
            self.by_term
                .entry(term)
                .or_default()
                .insert(id.to_owned());
        }
        for agreement in &agreements {
            let postings = self.by_agreement.entry(agreement.clone()).or_default();
            if postings.is_empty() {
                self.changed.insert(Dependency::Agreement(agreement.clone()));
            }
            postings.insert(id.to_owned());
        }
        if let Some(c) = &code {
            let postings = self.by_code.entry(c.clone()).or_default();
            if postings.is_empty() {
                self.changed.insert(Dependency::Code(c.clone()));
            }
            postings.insert(id.to_owned());
        }
        self.checked.insert(
            id.to_owned(),
            CheckedPosting {
                keys,
                key_failed,
                term_failed,
                order_id,
                trade_id,
                occurrence_ids,
                term_id,
                agreements,
                code,
            },
        );
    }

    pub(super) fn refresh_order(&mut self, view: &View, ledger: &AccountLedger, order_id: &str) {
        let Some(ids) = self.by_order.get(order_id) else {
            return;
        };
        let ids: Vec<String> = ids.iter().cloned().collect();
        for id in ids {
            self.refresh_posting(view, ledger, &id);
        }
    }

    pub(super) fn refresh_posting_and_order(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        id: &str,
    ) {
        let old_order = self
            .checked
            .get(id)
            .and_then(|entry| entry.order_id.clone());
        let new_order = ledger
            .order_fee_inputs
            .get(id)
            .map(|inputs| inputs.order_id.clone());
        self.refresh_posting(view, ledger, id);
        if let Some(order) = old_order {
            self.refresh_order(view, ledger, &order);
        }
        if let Some(order) = new_order {
            self.refresh_order(view, ledger, &order);
        }
    }

    pub(super) fn refresh_trade(&mut self, view: &View, ledger: &AccountLedger, trade_id: &str) {
        let Some(ids) = self.by_trade.get(trade_id) else {
            return;
        };
        let ids: Vec<String> = ids.iter().cloned().collect();
        for id in ids {
            self.refresh_posting_and_order(view, ledger, &id);
        }
    }

    pub(super) fn refresh_occurrence(&mut self, view: &View, ledger: &AccountLedger, occ: u64) {
        let Some(ids) = self.by_occurrence.get(&occ) else {
            return;
        };
        let ids: Vec<String> = ids.iter().cloned().collect();
        for id in ids {
            self.refresh_posting_and_order(view, ledger, &id);
        }
    }

    pub(super) fn refresh_term(&mut self, view: &View, ledger: &AccountLedger, term_id: u64) {
        let Some(ids) = self.by_term.get(&term_id) else {
            return;
        };
        let ids: Vec<String> = ids.iter().cloned().collect();
        for id in ids {
            self.refresh_posting(view, ledger, &id);
        }
    }

    pub(super) fn refresh_agreement(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        agreement: &Key,
        code: Option<&[u8]>,
    ) {
        let mut ids: BTreeSet<String> = BTreeSet::new();
        if let Some(set) = self.by_agreement.get(agreement) {
            ids.extend(set.iter().cloned());
        }
        if let Some(c) = code {
            if let Some(set) = self.by_code.get(c) {
                ids.extend(set.iter().cloned());
            }
        }
        for id in ids {
            self.refresh_posting_and_order(view, ledger, &id);
        }
    }

    /// A settlement the opening reflects is part of the opening, however late its record
    /// arrives: a venue's history is read after its balances, and activity before custody
    /// began is no condition of the account (ACCEPTANCE B2). Only a claim the opening does not
    /// reflect, or that nothing places, waits for its cash.
    pub(super) fn refresh_unapplied_claims(&mut self, ledger: &AccountLedger, clock: Option<ClockBound>) {
        let Some(at) = self.opening.and_then(|opening| stated(opening, ledger)) else {
            self.unapplied_claims = 0;
            return;
        };
        let bounds = ClockBounds::of(&at, clock);
        let mut unapplied = 0_u64;
        for claim in ledger.settlement_claims.values() {
            if claim.applied_cash.is_some() {
                continue;
            }
            let (placement, read) = place_bounded(
                &super::Placeable {
                    cut: claim.received_cut,
                    booked: claim.effective_at.as_ref(),
                    own: false,
                },
                &at,
                &bounds,
            );
            if read {
                self.clock_read = true;
                self.clock = clock;
            }
            if placement != Placement::Within {
                unapplied += 1;
            }
        }
        self.unapplied_claims = unapplied;
    }

    pub(super) fn refresh_all_terms(&mut self, view: &View, ledger: &AccountLedger) {
        self.checked.clear();
        self.key_counts.clear();
        self.duplicate_keys = 0;
        self.key_failures.clear();
        self.term_failures.clear();
        self.by_order.clear();
        self.by_trade.clear();
        self.by_occurrence.clear();
        self.by_term.clear();
        self.changed.extend(self.by_agreement.keys().cloned().map(Dependency::Agreement));
        self.changed.extend(self.by_code.keys().cloned().map(Dependency::Code));
        self.by_agreement.clear();
        self.by_code.clear();
        let ids: Vec<String> = self.after.iter().map(|(_, id)| id.clone()).collect();
        for id in ids {
            self.refresh_posting(view, ledger, &id);
        }
        let (_, clock) = view.law_basis(&ledger.origin);
        self.refresh_unapplied_claims(ledger, clock);
    }

    /// `O(1)` stepped verdict for every post-opening posting's term, uniqueness, and settlement
    /// claim coverage (exact equivalence with the whole-ledger walk in `View::conserved_ledger`).
    pub(super) fn terms_verdict(
        &self,
        view: &View,
        ledger: &AccountLedger,
    ) -> Result<(), Box<(Verdict<Q>, PoolCause)>> {
        if let Some(id) = self.key_failures.first() {
            if let Some(posting) = ledger.postings.get(id) {
                if let Err(reason) = view.desk_fee_key(ledger, id) {
                    return Err(Box::new((
                        Verdict::Rejected { reason },
                        PoolCause::Posting {
                            id: id.clone(),
                            amount: posting.amount.clone(),
                        },
                    )));
                }
            }
        }
        if self.duplicate_keys > 0 {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::DuplicatePosting,
                },
                PoolCause::DuplicateApplication,
            )));
        }
        if let Some(id) = self.term_failures.first() {
            if let Some(posting) = ledger.postings.get(id) {
                let check = view.check_recorded_posting(ledger, id, &posting.amount);
                return Err(Box::new((
                    check,
                    PoolCause::Posting {
                        id: id.clone(),
                        amount: posting.amount.clone(),
                    },
                )));
            }
        }
        if self.unapplied_claims > 0 {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::PostingTermMissing,
                },
                PoolCause::SettlementUnapplied,
            )));
        }
        Ok(())
    }

    /// The postings after the opening received between the last explained statement and the one
    /// at `cut`.
    fn between<'a>(
        &'a self,
        cut: u64,
    ) -> impl Iterator<Item = &'a (u64, String)> + 'a {
        let upper = (cut, String::new());
        match self.through {
            Some(through) => self.after.range((through, String::new())..upper),
            None => self.after.range(..upper),
        }
    }

    /// One statement after the opening. Explained by the last explained figure and every
    /// posting after the opening received since, it is where the next one starts from, and the
    /// account is established at it. Unexplained, the account is pending at it, until a later
    /// statement is explained: one that arrives ahead of the posting it reflects, or behind one
    /// it does not, is followed by one that reflects exactly what was received before it.
    fn walk(&mut self, ledger: &AccountLedger, cut: u64) -> bool {
        let back_to = match (self.last, self.opening) {
            (Some(last), _) => last,
            (None, Some(opening)) => opening,
            (None, None) => cut,
        };
        self.last = Some(cut);
        let (Some(previous), Some(later)) =
            (self.explained.clone(), ledger.cash_attestations.get(&cut))
        else {
            self.stopped = Some(cut);
            return false;
        };
        // The total that stood until now, if the venue now states another: explained at some
        // point while it stood, or never.
        if let Some(figure) = self.figure.take() {
            if figure.total == later.total_cash {
                self.figure = Some(figure);
            } else if !self.explained_while_standing(ledger, &figure, cut) {
                self.never.insert(figure.start);
            }
        }
        let mut state = explained_from(&previous);
        let mut expected = previous;
        for (_, id) in self.between(cut) {
            if let Some(posting) = ledger.postings.get(id) {
                state = explained_posting(&state, &posting.amount);
                expected = expected.add(&posting.amount);
            }
        }
        if conservation_admits(&explained_statement(
            Coordinate::Cash,
            &state,
            &later.total_cash,
        )) {
            self.explained = Some(later.total_cash.clone());
            self.through = Some(cut);
            self.stopped = None;
            self.figure = None;
            true
        } else {
            if self.stopped.is_none() {
                self.stopped = Some(cut);
            }
            if self.figure.is_none() {
                self.figure = Some(CashFigure {
                    start: cut,
                    back_to,
                    total: later.total_cash.clone(),
                    short: later.total_cash.sub(&expected),
                });
            }
            false
        }
    }

    /// Whether `figure` was, at some point between the statement before it and `until`, the
    /// last explained total plus the postings received by then: after it began to stand (it was
    /// stated ahead of a posting it reflects) or before (it was stated behind one).
    fn explained_while_standing(&self, ledger: &AccountLedger, figure: &CashFigure, until: u64) -> bool {
        let start = (figure.start, String::new());
        let mut ahead = figure.short.clone();
        for (_, id) in self.after.range(start.clone()..(until, String::new())) {
            if let Some(posting) = ledger.postings.get(id) {
                ahead = ahead.sub(&posting.amount);
                if ahead.is_zero() {
                    return true;
                }
            }
        }
        let from = match self.through {
            Some(through) if through > figure.back_to => through,
            Some(_) | None => figure.back_to,
        };
        let mut behind = figure.short.clone();
        for (_, id) in self.after.range((from, String::new())..start).rev() {
            if let Some(posting) = ledger.postings.get(id) {
                behind = behind.add(&posting.amount);
                if behind.is_zero() {
                    return true;
                }
            }
        }
        false
    }

    /// A statement of total cash received at `cut`, later than every record the state has read.
    /// False where the step does not decide the state and it is derived.
    pub(super) fn statement_received(
        &mut self,
        ledger: &AccountLedger,
        cut: u64,
        clock: Option<ClockBound>,
    ) -> bool {
        let Some(counted) = self.seen.statements.checked_add(1) else {
            return false;
        };
        self.seen.statements = counted;
        if ledger.cash_attestations.keys().next_back() != Some(&cut) {
            return false;
        }
        let Some(custody) = self.custody else {
            return true;
        };
        if cut < custody {
            return true;
        }
        if self.first.is_none() {
            self.first = Some(cut);
        }
        match self.opening {
            Some(_) => {
                self.walk(ledger, cut);
                true
            }
            None => {
                // Every posting was received before this statement, so it places each within
                // itself unless it states an instant on the clock a posting is booked on.
                let Some(attested) = ledger.cash_attestations.get(&cut) else {
                    return false;
                };
                if attested.as_of.is_some() {
                    return false;
                }
                self.opening = Some(cut);
                self.explained = Some(attested.total_cash.clone());
                self.refresh_unapplied_claims(ledger, clock);
                true
            }
        }
    }

    /// A posting received under an id the ledger did not hold, no earlier than every statement
    /// the state has read. False where the step does not decide the state and it is derived.
    pub(super) fn posting_received(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        id: &str,
        clock: Option<ClockBound>,
    ) -> bool {
        // A posting the ledger already held, delivered again (a venue's history is read whole on
        // every poll), changes nothing the state read.
        if self.seen == Seen::of(ledger) {
            return true;
        }
        let Some(counted) = self.seen.postings.checked_add(1) else {
            return false;
        };
        self.seen.postings = counted;
        let Some(posting) = ledger.postings.get(id) else {
            return false;
        };
        if ledger
            .cash_attestations
            .keys()
            .next_back()
            .is_some_and(|latest| posting.cut < *latest)
        {
            return false;
        }
        self.received.insert((posting.cut, id.to_owned()));
        let own = self.desk(view, ledger, id);
        if own {
            self.own.insert(id.to_owned());
        }
        // A posting never makes an earlier statement the opening: it can only leave the one
        // that is unplaced.
        let Some(opening) = self.opening else {
            return true;
        };
        let Some(at) = stated(opening, ledger) else {
            return false;
        };
        if self.clock_read && self.clock != clock {
            return false;
        }
        match self.place(ledger, id, own, &at, clock) {
            Some(Placement::Within) => true,
            Some(Placement::After) => {
                self.after.insert((posting.cut, id.to_owned()));
                self.refresh_posting_and_order(view, ledger, id);
                true
            }
            Some(Placement::Unplaced) => posting.amount.is_zero(),
            None => false,
        }
    }

    /// A record linking posting `id` to an order was received. False where the order it now
    /// names changes what the state holds beyond that posting's own place after the opening.
    pub(super) fn posting_linked(
        &mut self,
        view: &View,
        ledger: &AccountLedger,
        id: &str,
        clock: Option<ClockBound>,
    ) -> bool {
        let now = Seen::of(ledger);
        if now.postings != self.seen.postings || now.statements != self.seen.statements {
            return false;
        }
        self.seen = now;
        let Some(posting) = ledger.postings.get(id) else {
            // The posting itself is not received yet; its order is read when it is.
            return true;
        };
        let was = self.own.contains(id);
        let own = self.desk(view, ledger, id);
        if was == own {
            self.refresh_posting_and_order(view, ledger, id);
            return true;
        }
        if own {
            self.own.insert(id.to_owned());
        } else {
            self.own.remove(id);
        }
        // With statements before the opening, or none opening, the posting's new place may make
        // an earlier statement the opening.
        let Some(opening) = self.opening.filter(|opening| self.first == Some(*opening)) else {
            return false;
        };
        let Some(at) = stated(opening, ledger) else {
            return false;
        };
        if self.clock_read && self.clock != clock {
            return false;
        }
        let before = self.place(ledger, id, was, &at, clock);
        let after = self.place(ledger, id, own, &at, clock);
        if before == after {
            self.refresh_posting_and_order(view, ledger, id);
            return true;
        }
        // Its place changed: a statement already walked, or the one the law stopped at, may
        // have read it.
        if self.stopped.is_some() || self.through.is_some_and(|through| posting.cut < through) {
            return false;
        }
        match after {
            Some(Placement::After) => {
                self.after.insert((posting.cut, id.to_owned()));
                self.refresh_posting_and_order(view, ledger, id);
                true
            }
            Some(Placement::Within) => {
                self.after.remove(&(posting.cut, id.to_owned()));
                self.uncheck_posting(id);
                if let Some(inputs) = ledger.order_fee_inputs.get(id) {
                    self.refresh_order(view, ledger, &inputs.order_id);
                }
                true
            }
            Some(Placement::Unplaced) | None => false,
        }
    }

    /// The venue restated order `order`. False where that changes whether it is the desk's.
    pub(super) fn order_stated(&mut self, view: &View, ledger: &AccountLedger, order: &str) -> bool {
        if self.seen != Seen::of(ledger)
            || !self
                .orders
                .get(order)
                .is_none_or(|desk| *desk == view.desk_submitted(ledger, order))
        {
            return false;
        }
        self.refresh_order(view, ledger, order);
        true
    }

    /// The desk's submissions on the account changed. False where an order a posting names
    /// became, or stopped being, the desk's.
    pub(super) fn submissions_changed(&self, view: &View, ledger: &AccountLedger) -> bool {
        self.seen == Seen::of(ledger)
            && self
                .orders
                .iter()
                .all(|(order, desk)| *desk == view.desk_submitted(ledger, order))
    }

    /// The postings received after `cut`, in posting-id order.
    pub(super) fn received_after<'a>(
        &self,
        ledger: &'a AccountLedger,
        cut: u64,
    ) -> Vec<(&'a String, &'a super::PostingRecord)> {
        let Some(next) = cut.checked_add(1) else {
            return Vec::new();
        };
        let ids: BTreeSet<&String> = self
            .received
            .range((next, String::new())..)
            .map(|(_, id)| id)
            .collect();
        ids.into_iter()
            .filter_map(|id| ledger.postings.get_key_value(id))
            .collect()
    }

    /// The postings after the opening, in posting-id order.
    pub fn after<'a>(
        &self,
        ledger: &'a AccountLedger,
    ) -> Vec<(&'a String, &'a super::PostingRecord)> {
        let ids: BTreeSet<&String> = self.after.iter().map(|(_, id)| id).collect();
        ids.into_iter()
            .filter_map(|id| ledger.postings.get_key_value(id))
            .collect()
    }

    /// The law's verdict on the account's cash (ACCEPTANCE B2): each total stated after the
    /// opening that the account is established at is the last such total plus the postings
    /// after the opening received between the two, so it is the opening's plus every posting
    /// since. A total they do not explain leaves the account pending (the posting that explains
    /// it has not arrived, the statement was made before a posting already received, or the
    /// account moved without one), never refuted, since nothing states the postings are
    /// complete; it is pending until the venue states a total they do explain.
    /// Nothing before the opening is a condition. Where it does not hold: the verdict, and the
    /// step.
    pub(super) fn verdict(
        &self,
        ledger: &AccountLedger,
        clock: Option<ClockBound>,
    ) -> Result<Q, Box<(Verdict<Q>, PoolCause)>> {
        let pending = |cause| {
            Box::new((
                Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                },
                cause,
            ))
        };
        if !ledger.conflicts.is_empty() {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::AccountConflict,
                },
                PoolCause::Conflict,
            )));
        }
        let Some(custody) = self.custody else {
            return Err(pending(PoolCause::NoCustody));
        };
        let (Some(opening), Some(explained)) = (self.opening, self.explained.as_ref()) else {
            return Err(pending(ledger.no_opening(custody, &self.own, clock)));
        };
        let Some(cut) = self.stopped else {
            return Ok(explained.clone());
        };
        let postings: Vec<(String, Q)> = self
            .between(cut)
            .filter_map(|(_, id)| {
                ledger
                    .postings
                    .get(id)
                    .map(|posting| (id.clone(), posting.amount.clone()))
            })
            .collect();
        let expected = postings
            .iter()
            .fold(explained.clone(), |sum, (_, amount)| sum.add(amount));
        let stated = match ledger.cash_attestations.get(&cut) {
            Some(later) => later.total_cash.clone(),
            None => expected.clone(),
        };
        Err(pending(PoolCause::Unexplained(Box::new(Unexplained {
            opening,
            cut,
            previous: explained.clone(),
            postings,
            difference: stated.sub(&expected),
            expected,
            stated,
        }))))
    }
}

crate::encoding::record!(Seen { postings, statements, fee_inputs, posting_inputs, posting_terms, execution_postings, occurrences, published_posting_terms, settlement_claims, separate_commissions, fills });
crate::encoding::record!(CheckedPosting { keys, key_failed, term_failed, order_id, trade_id, occurrence_ids, term_id, agreements, code });
crate::encoding::record!(CashFigure { start, back_to, total, short });
