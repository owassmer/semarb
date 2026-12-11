//! Source-bound completed order cash groups. A fee-inclusive quote order supplies one
//! contractual debit; native wallet and commission rows remain its separate members.
//! This establishes the aggregate and its debit-prefix bound, not a fee allocation.

use std::collections::BTreeSet;

use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{check_cash_path, check_posting_term, compare_amounts,
    conservation_admits, sum_postings, Coordinate, TermPosting};
use exact::num::Q;
use exact::schema::Side;

use crate::{AccountLedger, OrderCashLegKind, PostingInputs, QuoteOrderCommitment, View};

fn missing() -> Verdict<Q> {
    Verdict::Rejected { reason: RejectReason::PostingTermMissing }
}

fn accept(verdict: Verdict<Q>) -> Result<(), Verdict<Q>> {
    if conservation_admits(&verdict) { Ok(()) } else { Err(verdict) }
}

fn equal(coordinate: Coordinate, computed: &Q, stated: &Q) -> Result<(), Verdict<Q>> {
    accept(compare_amounts(coordinate, computed, stated))
}

fn nonnegative(value: &Q) -> Result<(), Verdict<Q>> {
    accept(check_cash_path(value, &[], &[Q::zero()]))
}

impl View {
    /// Validate a member against the entire original order occurrence. An overridden amount
    /// changes only that keeper member, so adverse controls do not change its contractual inputs.
    pub fn check_order_cash(&self, ledger: &AccountLedger, id: &str, amount: &Q) -> Verdict<Q> {
        match self.order_cash(ledger, id, amount) {
            Ok(()) => Verdict::Established { checked: amount.clone() },
            Err(verdict) => verdict,
        }
    }

    /// Native completion of both the quote debit and acquired-asset wallet legs. The ordinary
    /// order closure additionally requires its independently recorded terminal statement and
    /// reconciled account snapshot at a later cut.
    pub(crate) fn completed_quote_order_postings(&self, ledger: &AccountLedger,
        order_id: &str, final_quantity: &Q) -> Option<Vec<String>>
    {
        let order = ledger.quote_order_commitments.get(order_id)?;
        if !conservation_admits(&exact::conservation::check_execution_quantity(
            final_quantity, std::slice::from_ref(&order.filled_base))) { return None; }
        let mut postings = Vec::new();
        let mut acquired = false;
        for account in self.accounts().values().filter(|account|
            account.origin == ledger.origin && account.account == ledger.account) {
            for leg in account.order_cash_legs.values().filter(|leg| leg.order_id == order_id) {
                let posting = account.postings.get(&leg.posting_id)?;
                if !conservation_admits(&self.check_order_cash(account, &leg.posting_id, &posting.amount)) {
                    return None;
                }
                if leg.kind == OrderCashLegKind::AcquiredAsset { acquired = true; }
                if account.asset == ledger.asset { postings.push(leg.posting_id.clone()); }
            }
        }
        (acquired && !postings.is_empty()).then_some(postings)
    }

    fn order_cash_source(&self, ledger: &AccountLedger, occurrence: u64, record: &str) -> bool {
        ledger.occurrence_sources.get(&occurrence).is_some_and(|sources|
            sources.iter().any(|source| source.record_id == record
                && source.source.source.id().registry() == b"venue-frame"
                && self.has_retained_source(&source.source)))
    }

    fn order_cash_law(&self, ledger: &AccountLedger, order: &QuoteOrderCommitment,
        kind: &str, inputs: Vec<(String, Q)>, amount: &Q) -> Result<(), Verdict<Q>>
    {
        let inputs = PostingInputs {
            occurrence_id: order.occurrence_id, record_id: order.record_id.clone(),
            posting_id: order.order_id.clone(), kind: kind.to_owned(), listing: order.listing.clone(),
            inputs, effective_at: Some(order.effective_at.clone()), order_id: Some(order.order_id.clone()),
        };
        let (occurrence, term, _) = self.bind_posting_inputs(&ledger.origin, &inputs).ok_or_else(missing)?;
        accept(check_posting_term(&TermPosting { occurrence_id: occurrence.id, term_id: term.id,
            amount: amount.clone() }, &occurrence, &term))
    }

    fn order_cash(&self, ledger: &AccountLedger, id: &str, amount: &Q) -> Result<(), Verdict<Q>> {
        let member = ledger.order_cash_legs.get(id).ok_or_else(missing)?;
        let mut candidates = self.accounts().values()
            .filter(|candidate| candidate.origin == ledger.origin && candidate.account == ledger.account)
            .filter_map(|candidate| candidate.quote_order_commitments.get(&member.order_id)
                .map(|order| (candidate, order)));
        let (quote, order) = candidates.next().ok_or_else(missing)?;
        if candidates.next().is_some() || !order.completed || order.fill_count == 0
            || quote.asset != order.quote_asset || order.base_asset == order.quote_asset
            || member.listing != order.listing || order.record_id != order.order_id
            || !self.order_cash_source(quote, order.occurrence_id, &order.record_id)
            || !quote.conflicts.is_empty() || !ledger.conflicts.is_empty() {
            return Err(missing());
        }
        nonnegative(&order.quote_size)?;
        nonnegative(&order.filled_base)?;
        nonnegative(&order.filled_quote)?;
        nonnegative(&order.total_fees)?;
        equal(Coordinate::Cash, &order.total_after_fees, &order.quote_size)?;
        self.order_cash_law(quote, order, "completed_quote_order_components",
            vec![("filled_quote".to_owned(), order.filled_quote.clone()),
                ("total_fees".to_owned(), order.total_fees.clone())], &order.total_after_fees)?;

        let executions: Vec<_> = quote.quote_executions.values()
            .filter(|execution| execution.order_id == order.order_id).collect();
        if executions.len() != order.fill_count { return Err(missing()); }
        let mut sizes = Vec::new();
        let mut execution_ids = BTreeSet::new();
        for execution in executions {
            if execution.listing != order.listing || execution.side != Side::Buy
                || order.effective_at.strictly_before(&execution.effective_at)
                || !execution_ids.insert(execution.record_id.as_str())
                || !self.order_cash_source(quote, execution.occurrence_id, &execution.record_id) {
                return Err(missing());
            }
            nonnegative(&execution.quote_size)?;
            sizes.push(execution.quote_size.clone());
        }
        equal(Coordinate::Cash, &sum_postings(&sizes), &order.filled_quote)?;

        let mut principal = Vec::new();
        let mut commission = Vec::new();
        let mut acquired = Vec::new();
        let mut wallet_ids = BTreeSet::new();
        let mut commission_ids = BTreeSet::new();
        for account in self.accounts().values().filter(|account|
            account.origin == ledger.origin && account.account == ledger.account) {
            for leg in account.order_cash_legs.values().filter(|leg| leg.order_id == order.order_id) {
                if leg.listing != order.listing
                    || account.posting_inputs.contains_key(&leg.posting_id)
                    || account.fee_posting_inputs.contains_key(&leg.posting_id)
                    || account.posting_terms.contains_key(&leg.posting_id)
                    || !self.order_cash_source(account, leg.occurrence_id, &leg.record_id) {
                    return Err(missing());
                }
                let posting = account.postings.get(&leg.posting_id).ok_or_else(missing)?;
                if posting.effective_at.is_none() { return Err(missing()); }
                let value = if account.asset == ledger.asset && leg.posting_id == id {
                    amount.clone()
                } else { posting.amount.clone() };
                match leg.kind {
                    OrderCashLegKind::Principal => {
                        if account.asset != order.quote_asset || !wallet_ids.insert(leg.record_id.as_str()) {
                            return Err(missing());
                        }
                        nonnegative(&value.neg())?;
                        principal.push(value);
                    }
                    OrderCashLegKind::Commission => {
                        if account.asset != order.quote_asset || !execution_ids.contains(leg.record_id.as_str())
                            || !commission_ids.insert(leg.record_id.as_str()) { return Err(missing()); }
                        nonnegative(&value.neg())?;
                        commission.push(value);
                    }
                    OrderCashLegKind::AcquiredAsset => {
                        if account.asset != order.base_asset || !wallet_ids.insert(leg.record_id.as_str()) {
                            return Err(missing());
                        }
                        nonnegative(&value)?;
                        acquired.push(value);
                    }
                }
            }
        }
        if principal.len() != order.fill_count || commission.len() != order.fill_count {
            return Err(missing());
        }
        equal(Coordinate::Cash, &sum_postings(&principal), &order.filled_quote.neg())?;
        equal(Coordinate::Cash, &sum_postings(&commission), &order.total_fees.neg())?;
        principal.extend(commission);
        self.order_cash_law(quote, order, "completed_quote_order_cash",
            vec![("quote_size".to_owned(), order.quote_size.clone())], &sum_postings(&principal))?;
        // Every member is a debit and their complete sum is the configured budget. Thus the
        // same bound holds for any unresolved within-timestamp order; none is asserted here.
        accept(check_cash_path(&order.quote_size, &principal, &vec![Q::zero(); principal.len() + 1]))?;
        match member.kind {
            OrderCashLegKind::Principal | OrderCashLegKind::Commission => Ok(()),
            OrderCashLegKind::AcquiredAsset => {
                if acquired.len() != order.fill_count { return Err(missing()); }
                self.order_cash_law(quote, order, "completed_order_asset",
                    vec![("filled_base".to_owned(), order.filled_base.clone())], &sum_postings(&acquired))
            }
        }
    }
}
