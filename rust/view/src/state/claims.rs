//! The partition of an account's recorded cash by settlement claim, as a standing state.
//!
//! [`AccountLedger::claim_cash`] states the partition over the whole ledger: every fill's
//! listing is a claim, and every posting belongs to the claim of the execution it names or of
//! the listing its inputs name. [`Claims`] holds the same partition and is stepped by the one
//! record received: a posting, a record that states one posting's edges or inputs, a fill, a
//! commission's identity. A step reads the postings that record reaches, not the account's.
//!
//! A reader takes the stepped state only while it has read every record its ledger holds
//! ([`AccountLedger::claim_groups`]); otherwise the partition over the ledger. The two are held
//! equal on recorded tapes ([`super::View::check_claims`]).
use std::collections::{BTreeMap, BTreeSet};

use exact::num::Q;

use super::recovery::ClaimCash;
use super::{scoped_key, AccountLedger, Key};

/// How many of each record the state has read.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct ClaimsSeen {
    pub postings: usize,
    pub fills: usize,
    pub posting_inputs: usize,
    pub fee_inputs: usize,
    pub execution_postings: usize,
    pub posting_terms: usize,
    pub settlement_claims: usize,
    pub separate_commissions: usize,
}

impl ClaimsSeen {
    fn of(ledger: &AccountLedger) -> Self {
        Self {
            postings: ledger.postings.len(),
            fills: ledger.fills.len(),
            posting_inputs: ledger.posting_inputs.len(),
            fee_inputs: ledger.order_fee_inputs.len(),
            execution_postings: ledger.execution_postings.len(),
            posting_terms: ledger.posting_terms.len(),
            settlement_claims: ledger.settlement_claims.len(),
            separate_commissions: ledger.separate_commissions.len(),
        }
    }
}

/// Where one posting stands in the partition.
#[derive(Clone, PartialEq, Eq)]
pub enum Claim {
    /// Its records contradict each other, or name an execution the ledger does not hold.
    Refused,
    /// A posting of an execution: its principal, or a commission on it.
    Execution {
        listing: Key,
        order: String,
        trade: String,
        principal: bool,
        amount: Q,
    },
    /// A posting no execution names, of the listing its inputs name; a settlement's discharges
    /// the record it is of.
    Unlinked {
        listing: Key,
        discharge: Option<String>,
        amount: Q,
    },
}

/// One record of an account's cash, as a step reads it.
pub(super) enum Brought<'a> {
    Posting(&'a str),
    Fill(&'a str),
    Commission { trade: &'a str, posting: &'a str },
    Rest,
}

/// The partition's standing state for one cash ledger.
#[derive(Clone, Default)]
pub struct Claims {
    pub(super) seen: ClaimsSeen,
    claims: BTreeMap<String, Claim>,
    refused: BTreeSet<String>,
    /// The postings whose records name each trade, held or not.
    naming: BTreeMap<String, BTreeSet<String>>,
    /// The trades whose separate commission names each posting id.
    commission_for: BTreeMap<String, BTreeSet<String>>,
    /// The postings no execution names, by the listing their inputs name.
    unlinked: BTreeMap<Key, BTreeSet<String>>,
    groups: BTreeMap<Key, ClaimCash>,
    /// How many postings state each trade's principal, and its commissions: how many, and
    /// their sum.
    principals: BTreeMap<String, u64>,
    commissions: BTreeMap<String, (u64, Q)>,
    doubled: BTreeSet<String>,
    /// The listing each order's first fill was of, and whether an order has fills of two.
    order_listing: BTreeMap<String, Key>,
    spanning: bool,
    /// How many times the state was derived over the ledger.
    pub derived: u64,
}

fn read(ledger: &AccountLedger, id: &str) -> (Option<Claim>, Vec<String>) {
    let Some(post) = ledger.postings.get(id) else {
        return (None, Vec::new());
    };
    let input = ledger.posting_inputs.get(id);
    let fee = ledger.order_fee_inputs.get(id);
    let mut edges: Vec<(&String, &String)> = Vec::new();
    if let Some((order, trade)) = ledger.execution_postings.get(id) {
        edges.push((order, trade));
    }
    if let Some(inputs) = input {
        if let Some(order) = &inputs.order_id {
            edges.push((order, &inputs.record_id));
        }
    }
    if let Some(inputs) = fee {
        edges.push((&inputs.order_id, &inputs.record_id));
    }
    let named: Vec<String> = edges.iter().map(|(_, trade)| (*trade).clone()).collect();
    let claim = if let Some(&(order, trade)) = edges.first() {
        if edges.iter().any(|edge| *edge != (order, trade)) {
            Some(Claim::Refused)
        } else {
            match ledger.fills.get(trade) {
                None => Some(Claim::Refused),
                Some(fill) => {
                    if fill.order_id != *order
                        || input.is_some_and(|inputs| inputs.listing != fill.listing)
                        || fee.is_some_and(|inputs| inputs.listing != fill.listing)
                        || ledger
                            .posting_terms
                            .get(id)
                            .and_then(|evidence| evidence.order_id.as_ref())
                            .is_some_and(|named| named != order)
                    {
                        Some(Claim::Refused)
                    } else {
                        Some(Claim::Execution {
                            listing: scoped_key(fill.listing.id()),
                            order: order.clone(),
                            trade: trade.clone(),
                            principal: input
                                .is_some_and(|inputs| inputs.kind == "execution_principal"),
                            amount: post.amount.clone(),
                        })
                    }
                }
            }
        }
    } else if let Some(inputs) = input {
        Some(Claim::Unlinked {
            listing: scoped_key(inputs.listing.id()),
            discharge: (ledger.settlement_claims.contains_key(id)
                || inputs.kind == "settlement_revenue")
                .then(|| inputs.record_id.clone()),
            amount: post.amount.clone(),
        })
    } else if ledger
        .posting_terms
        .get(id)
        .is_some_and(|evidence| evidence.order_id.is_some())
    {
        Some(Claim::Refused)
    } else {
        None
    };
    (claim, named)
}

impl Claims {
    /// The state has read every record the ledger holds.
    pub(super) fn current(&self, ledger: &AccountLedger) -> bool {
        self.seen == ClaimsSeen::of(ledger)
    }

    /// The partition, where the account's records admit one.
    pub fn groups(&self) -> Option<&BTreeMap<Key, ClaimCash>> {
        (self.refused.is_empty() && self.doubled.is_empty() && !self.spanning)
            .then_some(&self.groups)
    }

    /// The partition over the whole ledger, built by the steps.
    pub(super) fn derive(ledger: &AccountLedger) -> Self {
        let mut claims = Self::default();
        for (trade, posting) in &ledger.separate_commissions {
            claims
                .commission_for
                .entry(posting.clone())
                .or_default()
                .insert(trade.clone());
        }
        for trade in ledger.fills.keys() {
            claims.fill(ledger, trade);
        }
        for id in ledger.postings.keys() {
            claims.posting(ledger, id);
        }
        for trade in ledger.fills.keys() {
            claims.flag(ledger, trade);
        }
        claims.seen = ClaimsSeen::of(ledger);
        claims
    }

    /// One record was received. The postings it reaches are read again.
    pub(super) fn step(&mut self, ledger: &AccountLedger, brought: &Brought<'_>) {
        match brought {
            Brought::Posting(id) => {
                self.posting(ledger, id);
                // A commission the venue states apart is read against its own posting, even when
                // that posting arrived before its execution edge.
                let trades: Vec<String> = match self.commission_for.get(*id) {
                    Some(trades) => trades.iter().cloned().collect(),
                    None => Vec::new(),
                };
                for trade in trades {
                    self.flag(ledger, &trade);
                }
            }
            Brought::Fill(trade) => {
                self.fill(ledger, trade);
                let naming: Vec<String> = match self.naming.get(*trade) {
                    Some(ids) => ids.iter().cloned().collect(),
                    None => Vec::new(),
                };
                for id in naming {
                    self.posting(ledger, &id);
                }
                if let Some(id) = ledger.separate_commissions.get(*trade) {
                    self.posting(ledger, id);
                }
                self.flag(ledger, trade);
            }
            Brought::Commission { trade, posting } => {
                self.commission_for
                    .entry((*posting).to_owned())
                    .or_default()
                    .insert((*trade).to_owned());
                self.posting(ledger, posting);
                self.flag(ledger, trade);
            }
            Brought::Rest => {}
        }
        self.seen = ClaimsSeen::of(ledger);
    }

    /// Settlement postings created, changed, or removed by reconciling a claim on this event.
    pub(super) fn reconcile(&mut self, ledger: &AccountLedger, ids: &[(String, bool)]) {
        if ids.is_empty() {
            return;
        }
        for (id, _) in ids {
            self.posting(ledger, id);
        }
        self.seen = ClaimsSeen::of(ledger);
    }

    fn fill(&mut self, ledger: &AccountLedger, trade: &str) {
        let Some(fill) = ledger.fills.get(trade) else {
            return;
        };
        let key = scoped_key(fill.listing.id());
        match self.order_listing.get(&fill.order_id) {
            Some(listing) if *listing != key => self.spanning = true,
            Some(_) => {}
            None => {
                self.order_listing.insert(fill.order_id.clone(), key.clone());
            }
        }
        let opened = !self.groups.contains_key(&key);
        let row = self.groups.entry(key.clone()).or_default();
        row.orders.entry(fill.order_id.clone()).or_default();
        row.trades.insert(fill.trade_id.clone());
        if opened {
            // The claim exists from its first fill: the postings that name its listing and no
            // execution join it now.
            if let Some(ids) = self.unlinked.get(&key) {
                for id in ids {
                    if let Some(Claim::Unlinked {
                        discharge, amount, ..
                    }) = self.claims.get(id)
                    {
                        if let Some(record) = discharge {
                            row.discharges.insert(record.clone());
                        }
                        row.postings.insert(id.clone(), amount.clone());
                    }
                }
            }
        }
    }

    /// Posting `id` as its records now state it: what it stood as is withdrawn, and what it
    /// stands as entered.
    fn posting(&mut self, ledger: &AccountLedger, id: &str) {
        if let Some(stood) = self.claims.remove(id) {
            self.withdraw(ledger, id, &stood);
        }
        self.refused.remove(id);
        let (claim, named) = read(ledger, id);
        for trade in named {
            self.naming.entry(trade).or_default().insert(id.to_owned());
        }
        let Some(claim) = claim else {
            return;
        };
        match &claim {
            Claim::Refused => {
                self.refused.insert(id.to_owned());
            }
            Claim::Execution {
                listing,
                order,
                trade,
                principal,
                amount,
            } => {
                if let Some(row) = self.groups.get_mut(listing) {
                    if let Some(postings) = row.orders.get_mut(order) {
                        postings.insert(id.to_owned());
                    }
                    row.postings.insert(id.to_owned(), amount.clone());
                }
                if *principal {
                    let count = self.principals.entry(trade.clone()).or_insert(0);
                    if let Some(next) = count.checked_add(1) {
                        *count = next;
                    }
                    if *count > 1 {
                        self.doubled.insert(trade.clone());
                    }
                } else {
                    let (count, sum) = self
                        .commissions
                        .entry(trade.clone())
                        .or_insert((0, Q::zero()));
                    if let Some(next) = count.checked_add(1) {
                        *count = next;
                    }
                    *sum = sum.add(amount);
                }
                self.flag(ledger, trade);
            }
            Claim::Unlinked {
                listing,
                discharge,
                amount,
            } => {
                self.unlinked
                    .entry(listing.clone())
                    .or_default()
                    .insert(id.to_owned());
                if let Some(row) = self.groups.get_mut(listing) {
                    if let Some(record) = discharge {
                        row.discharges.insert(record.clone());
                    }
                    row.postings.insert(id.to_owned(), amount.clone());
                }
            }
        }
        self.claims.insert(id.to_owned(), claim);
    }

    fn withdraw(&mut self, ledger: &AccountLedger, id: &str, stood: &Claim) {
        match stood {
            Claim::Refused => {}
            Claim::Execution {
                listing,
                order,
                trade,
                principal,
                amount,
            } => {
                if let Some(row) = self.groups.get_mut(listing) {
                    if let Some(postings) = row.orders.get_mut(order) {
                        postings.remove(id);
                    }
                    row.postings.remove(id);
                }
                if *principal {
                    if let Some(count) = self.principals.get_mut(trade) {
                        if let Some(fewer) = count.checked_sub(1) {
                            *count = fewer;
                        }
                        if *count <= 1 {
                            self.doubled.remove(trade);
                        }
                        if *count == 0 {
                            self.principals.remove(trade);
                        }
                    }
                } else if let Some((count, sum)) = self.commissions.get_mut(trade) {
                    if let Some(fewer) = count.checked_sub(1) {
                        *count = fewer;
                    }
                    *sum = sum.sub(amount);
                    if *count == 0 {
                        self.commissions.remove(trade);
                    }
                }
                self.flag(ledger, trade);
            }
            Claim::Unlinked { listing, .. } => {
                if let Some(ids) = self.unlinked.get_mut(listing) {
                    ids.remove(id);
                }
                if let Some(row) = self.groups.get_mut(listing) {
                    row.postings.remove(id);
                    // A record is discharged while any posting left in the claim is of it.
                    row.discharges.clear();
                    if let Some(ids) = self.unlinked.get(listing) {
                        for other in ids {
                            if let Some(Claim::Unlinked {
                                discharge: Some(record),
                                ..
                            }) = self.claims.get(other)
                            {
                                row.discharges.insert(record.clone());
                            }
                        }
                    }
                }
            }
        }
    }

    /// Whether `trade` has its principal, and commissions that sum to the one reported.
    fn flag(&mut self, ledger: &AccountLedger, trade: &str) {
        let Some(fill) = ledger.fills.get(trade) else {
            return;
        };
        let Some(row) = self.groups.get_mut(&scoped_key(fill.listing.id())) else {
            return;
        };
        if self.principals.contains_key(trade) {
            row.without_principal.remove(trade);
        } else {
            row.without_principal.insert(trade.to_owned());
        }
        if self
            .commissions
            .get(trade)
            .is_some_and(|(_, sum)| Some(sum.neg()) == ledger.reported_commission(trade))
        {
            row.without_matching_commission.remove(trade);
        } else {
            row.without_matching_commission.insert(trade.to_owned());
        }
    }
}

crate::encoding::record!(ClaimsSeen { postings, fills, posting_inputs, fee_inputs, execution_postings, posting_terms, settlement_claims, separate_commissions });
crate::encoding::choice!(Claim {
    0 => Refused,
    1 => Execution { listing, order, trade, principal, amount },
    2 => Unlinked { listing, discharge, amount },
});
crate::encoding::record!(Claims { seen, claims, refused, naming, commission_for, unlinked, groups, principals, commissions, doubled, order_listing, spanning, derived });

#[cfg(test)]
mod tests {
    use exact::name::{Agreement, Asset, Scoped};
    use exact::num::{PosMag, Sign, Q};
    use exact::schema::Side;

    use crate::{AccountFact, Event, OrderIntent, PostingInputs, Stamp, View};

    fn q(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).expect("nonzero"))
    }

    fn usd() -> Asset {
        Asset::of(Scoped::of(b"asset", b"USD"))
    }

    fn listing(code: &[u8]) -> Agreement {
        Agreement::of(Scoped::of(b"listing", code))
    }

    fn stamp(n: u64) -> Stamp {
        Stamp {
            wall_ns: n,
            monotonic_ns: n,
        }
    }

    fn step(view: &mut View, cut: u64, event: Event) {
        view.apply_ledger(cut, stamp(cut), &event);
        if let Err(err) = view.check_claims() {
            panic!("at cut {cut}: {err}");
        }
    }

    #[test]
    fn separate_commission_before_posting_and_execution_before_fill_step_identically() {
        let mut view = View::default();
        let m1 = listing(b"M1");
        let m2 = listing(b"M2");

        // SeparateCommission arrives BEFORE the CashPosting and BEFORE the Fill or ExecutionPosting.
        step(
            &mut view,
            1,
            Event::AccountEvidence {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                fact: AccountFact::SeparateCommission {
                    trade_id: "t1".into(),
                    posting_id: "comm:t1".into(),
                },
            },
        );
        // ExecutionPosting arrives BEFORE the Fill (initially Refused).
        step(
            &mut view,
            2,
            Event::AccountEvidence {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                fact: AccountFact::ExecutionPosting {
                    posting_id: "fill_p:t1".into(),
                    order_id: "o1".into(),
                    trade_id: "t1".into(),
                },
            },
        );
        step(
            &mut view,
            3,
            Event::CashPosting {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                posting_id: "fill_p:t1".into(),
                amount: q(56, 100).neg(),
                kind: "execution_principal".into(),
                effective_at: None,
                order: None,
            },
        );
        step(
            &mut view,
            4,
            Event::AccountEvidence {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                fact: AccountFact::PostingInputs {
                    posting: PostingInputs {
                        occurrence_id: 1,
                        record_id: "t1".into(),
                        posting_id: "fill_p:t1".into(),
                        kind: "execution_principal".into(),
                        listing: m1.clone(),
                        inputs: Vec::new(),
                        effective_at: None,
                        order_id: Some("o1".into()),
                    },
                },
            },
        );
        // Fill arrives: clears Refused on fill_p:t1, opens claim group for m1.
        step(
            &mut view,
            5,
            Event::Fill {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                listing: m1.clone(),
                order_id: "o1".into(),
                trade_id: "t1".into(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                price: q(56, 100),
                qty: q(1, 1),
                fee: Q::zero(),
            },
        );
        // Commission posting arrives without execution_postings edge yet, then gets its edge.
        step(
            &mut view,
            6,
            Event::CashPosting {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                posting_id: "comm:t1".into(),
                amount: q(1, 100).neg(),
                kind: "commission".into(),
                effective_at: None,
                order: None,
            },
        );
        step(
            &mut view,
            7,
            Event::AccountEvidence {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                fact: AccountFact::ExecutionPosting {
                    posting_id: "comm:t1".into(),
                    order_id: "o1".into(),
                    trade_id: "t1".into(),
                },
            },
        );
        let ledger = view.account("ibkr", "U1", &usd()).expect("ledger");
        assert_eq!(ledger.claims.derived, 0);
        let groups = ledger.claims.groups().expect("valid partition");
        let row = &groups[&crate::state::scoped_key(m1.id())];
        assert!(row.without_principal.is_empty());
        assert!(row.without_matching_commission.is_empty());

        // Order spanning two listings refuses the partition identically to claim_cash.
        step(
            &mut view,
            8,
            Event::Fill {
                origin: "ibkr".into(),
                account: "U1".into(),
                asset: usd(),
                listing: m2,
                order_id: "o1".into(),
                trade_id: "t2".into(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                price: q(10, 100),
                qty: q(1, 1),
                fee: Q::zero(),
            },
        );
        let ledger = view.account("ibkr", "U1", &usd()).expect("ledger");
        assert!(ledger.claims.groups().is_none());
        assert_eq!(ledger.claims.derived, 0);
    }
}
