//! Native closed-position statements and execution-clock collateral evidence.
//! Indexing binds original records; all amounts and equalities use the exact kernel.

use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{check_posting_term, compare_amounts, conservation_admits, sum_postings, Coordinate, TermPosting};
use exact::instant::UtcInstant;
use exact::name::Agreement;
use exact::num::{Mag, Q};
use exact::schema::{Side, SourceVersion};

use crate::{AccountLedger, FillRecord, PostingInputs, MarketPositionStatement, View};

/// The original position application, whether or not a cash application has arrived.
pub struct SettlementPositionApplication {
    pub inputs: PostingInputs,
    pub quantity: Option<Q>,
    pub native_sources: Vec<crate::OccurrenceSource>,
    pub check: Verdict<Q>,
}

/// A separately retained cash application. A missing or partial/refuted application is not
/// discarded, and does not become proof that the original entitlement was extinguished.
pub struct SettlementCashApplication {
    pub asset: exact::name::Asset,
    pub inputs: PostingInputs,
    pub posting: Option<crate::PostingRecord>,
    pub native_sources: Vec<crate::OccurrenceSource>,
    pub check: Verdict<Q>,
}

/// Source identity joins the position obligation and its cash applications. These records are
/// independent of today's position inventory, which may already report a zero holding.
pub struct SettlementOccurrence {
    pub record_id: String,
    pub listing: Agreement,
    pub positions: Vec<SettlementPositionApplication>,
    pub cash: Vec<SettlementCashApplication>,
    pub closed_statements: Vec<MarketPositionStatement>,
}

fn occurrence<'a>(rows: &'a mut std::collections::BTreeMap<(crate::Key, String), SettlementOccurrence>,
    listing: &Agreement, record_id: &str) -> &'a mut SettlementOccurrence
{
    rows.entry((crate::scoped_key(listing.id()), record_id.to_owned())).or_insert_with(||
        SettlementOccurrence { record_id: record_id.to_owned(), listing: listing.clone(),
            positions: Vec::new(), cash: Vec::new(), closed_statements: Vec::new() })
}

fn missing() -> Verdict<Q> {
    Verdict::Rejected { reason: RejectReason::PostingTermMissing }
}

fn equal(coordinate: Coordinate, computed: &Q, stated: &Q) -> Result<(), Verdict<Q>> {
    let verdict = compare_amounts(coordinate, computed, stated);
    if conservation_admits(&verdict) { Ok(()) } else { Err(verdict) }
}

fn input<'a>(posting: &'a PostingInputs, name: &str) -> Option<&'a Q> {
    let mut matching = posting.inputs.iter().filter(|(field, _)| field == name);
    let value = &matching.next()?.1;
    if matching.next().is_none() { Some(value) } else { None }
}

fn native<'a>(ledger: &'a AccountLedger, listing: &Agreement)
    -> Option<Vec<(&'a FillRecord, &'a PostingInputs)>>
{
    let mut executions = Vec::new();
    for fill in ledger.fills.values().filter(|fill| fill.listing == *listing) {
        let mut postings = ledger.posting_inputs.values().filter(|posting|
            posting.kind == "execution_principal" && posting.record_id == fill.trade_id
                && posting.listing == fill.listing);
        let posting = postings.next()?;
        if postings.next().is_some() || posting.effective_at.is_none() { return None; }
        executions.push((fill, posting));
    }
    Some(executions)
}

impl View {
    /// The issuer's finalization clock and determination remain separate from constituting
    /// contract terms. Both must be carried by retained original native frames, and every
    /// reported finalization clock attached to this determination must agree.
    pub fn native_settlement_clock(&self, origin: &str, listing: &Agreement)
        -> Option<(&UtcInstant, Vec<SourceVersion>)>
    {
        let fix = self.payout_fix(listing)?;
        if fix.preliminary || fix.disputed { return None; }
        let mut clocks = self.lifecycle_signals().get(&crate::scoped_key(listing.id()))?.iter()
            .filter(|record| record.origin == origin && record.target == *listing
                && record.kind == crate::LifecycleKind::Finalized
                && fix.records.contains(&Mag::from_u64(record.cut)))
            .filter_map(|record| record.effective_at.as_ref().map(|at| (record, at)));
        let (first, paid_at) = clocks.next()?;
        for (_, other) in clocks {
            if other.ticks_ns() != paid_at.ticks_ns() { return None; }
        }
        let mut sources = Vec::new();
        // Repeated receipts of the same native bytes do not create a second source version.
        // The original clock and determination are the premises; later agreeing observations
        // add no premise, while a conflicting clock above still prevents the join.
        for record in [fix.record.clone(), Mag::from_u64(first.cut)] {
            let mut retained = self.source_lineages().values().flat_map(|lineage| &lineage.revisions)
                .filter(|revision| revision.record == record && revision.has_body()
                    && revision.version.source.id().registry() == b"venue-frame");
            let original = retained.next()?;
            for source in std::iter::once(original).chain(retained).map(|revision| &revision.version) {
                if !sources.contains(source) { sources.push(source.clone()); }
            }
        }
        Some((paid_at, sources))
    }

    /// The native settlement's gross YES/NO execution counts must include every retained
    /// execution for this listing. The independent history compiler supplies full-universe
    /// coverage; this check never promotes a matching partial prefix to that assertion.
    pub fn check_settlement_execution_membership(&self, ledger: &AccountLedger, posting: &PostingInputs) -> Verdict<Q> {
        let Some(at) = posting.effective_at.as_ref() else { return missing(); };
        let Some(executions) = native(ledger, &posting.listing) else { return missing(); };
        let mut yes = Vec::new();
        let mut no = Vec::new();
        for (fill, principal) in executions {
            if principal.effective_at.as_ref().is_none_or(|executed| at.strictly_before(executed))
                || !self.native_statement_source(ledger, principal.occurrence_id, &principal.record_id) {
                return missing();
            }
            match fill.side { Side::Buy => yes.push(fill.qty.clone()), Side::Sell => no.push(fill.qty.clone()) }
        }
        for (name, quantities) in [("yes_count", yes), ("no_count", no)] {
            let Some(stated) = input(posting, name) else { return missing(); };
            let check = exact::conservation::check_execution_quantity(stated, &quantities);
            if !conservation_admits(&check) { return check; }
        }
        Verdict::Established { checked: Q::zero() }
    }

    pub fn settlement_occurrences(&self, origin: &str, account: &str) -> Vec<SettlementOccurrence> {
        let mut rows = std::collections::BTreeMap::new();
        if let Some(ledger) = self.account_positions(origin, account) {
            for inputs in ledger.posting_inputs.values().filter(|inputs| inputs.kind == "settlement_position") {
                let quantity = ledger.positions.get(&crate::scoped_key(inputs.listing.id()))
                    .and_then(|position| position.postings.get(&inputs.posting_id)).cloned();
                let check = match &quantity {
                    Some(quantity) => self.check_recorded_position(origin, ledger, &inputs.listing,
                        &inputs.posting_id, quantity),
                    None => missing(),
                };
                occurrence(&mut rows, &inputs.listing, &inputs.record_id).positions.push(SettlementPositionApplication {
                    inputs: inputs.clone(), quantity, check,
                    native_sources: ledger.occurrence_sources.get(&inputs.occurrence_id).into_iter().flatten().cloned().collect(),
                });
            }
        }
        for ledger in self.accounts().values().filter(|ledger| ledger.origin == origin && ledger.account == account) {
            for inputs in ledger.posting_inputs.values().filter(|inputs| inputs.kind == "settlement_cash") {
                let posting = ledger.postings.get(&inputs.posting_id).cloned();
                let check = match &posting {
                    Some(posting) => self.check_recorded_posting(ledger, &inputs.posting_id, &posting.amount),
                    None => missing(),
                };
                occurrence(&mut rows, &inputs.listing, &inputs.record_id).cash.push(SettlementCashApplication {
                    asset: ledger.asset.clone(), inputs: inputs.clone(), posting, check,
                    native_sources: ledger.occurrence_sources.get(&inputs.occurrence_id).into_iter().flatten().cloned().collect(),
                });
            }
            for statement in ledger.market_position_statements.values() {
                occurrence(&mut rows, &statement.listing, &statement.record_id).closed_statements.push(statement.clone());
            }
        }
        rows.into_values().collect()
    }

    fn native_statement_source(&self, ledger: &AccountLedger, occurrence: u64, record: &str) -> bool {
        ledger.occurrence_sources.get(&occurrence).is_some_and(|sources| sources.iter().any(|source|
            source.record_id == record && self.has_retained_source(&source.source)))
    }

    /// A collateral step is bound to the actual execution prefix at its source timestamp.
    /// Equal-clock records are one group; no synthetic within-group ordering is asserted.
    pub fn check_collateral_step(&self, ledger: &AccountLedger, posting: &PostingInputs) -> Verdict<Q> {
        match self.collateral_step(ledger, posting) {
            Ok(()) => Verdict::Established { checked: Q::zero() },
            Err(verdict) => verdict,
        }
    }

    fn collateral_step(&self, ledger: &AccountLedger, posting: &PostingInputs) -> Result<(), Verdict<Q>> {
        let at = posting.effective_at.as_ref().ok_or_else(missing)?;
        let executions = native(ledger, &posting.listing).ok_or_else(missing)?;
        let mut before_yes = Vec::new();
        let mut before_no = Vec::new();
        let mut after_yes = Vec::new();
        let mut after_no = Vec::new();
        let mut caused = false;
        for (fill, principal) in executions {
            let time = principal.effective_at.as_ref().ok_or_else(missing)?;
            if at.strictly_before(time) { continue; }
            if !self.native_statement_source(ledger, principal.occurrence_id, &principal.record_id) {
                return Err(missing());
            }
            caused |= time.ticks_ns() == at.ticks_ns();
            let (before, after) = match fill.side {
                Side::Buy => (&mut before_yes, &mut after_yes),
                Side::Sell => (&mut before_no, &mut after_no),
            };
            if time.strictly_before(at) { before.push(fill.qty.clone()); }
            after.push(fill.qty.clone());
        }
        if !caused { return Err(missing()); }
        for (name, quantities) in [("before_yes", before_yes), ("before_no", before_no),
            ("after_yes", after_yes), ("after_no", after_no)] {
            equal(Coordinate::Position, &sum_postings(&quantities), input(posting, name).ok_or_else(missing)?)?;
        }
        Ok(())
    }

    /// Reconcile every retained historical closed-position statement, including one that
    /// arrives after a native settlement row already supplied the cash posting.
    pub fn check_market_position_statement(&self, ledger: &AccountLedger, statement: &MarketPositionStatement) -> Verdict<Q> {
        match self.market_position_statement(ledger, statement) {
            Ok(()) => Verdict::Established { checked: Q::zero() },
            Err(verdict) => verdict,
        }
    }

    fn market_position_statement(&self, ledger: &AccountLedger, statement: &MarketPositionStatement) -> Result<(), Verdict<Q>> {
        if !self.native_statement_source(ledger, statement.occurrence_id, &statement.record_id) {
            return Err(missing());
        }
        equal(Coordinate::Position, &statement.remaining_quantity, &Q::zero())?;
        equal(Coordinate::Cash, &statement.remaining_cost, &Q::zero())?;
        let executions = native(ledger, &statement.listing).ok_or_else(missing)?;
        let mut principal = Vec::new();
        let mut fees = Vec::new();
        let mut yes = Vec::new();
        let mut no = Vec::new();
        for (fill, posting) in executions {
            let at = posting.effective_at.as_ref().ok_or_else(missing)?;
            if statement.updated_at.strictly_before(at)
                || !self.native_statement_source(ledger, posting.occurrence_id, &posting.record_id) {
                return Err(missing());
            }
            principal.push(ledger.postings.get(&posting.posting_id).ok_or_else(missing)?.amount.neg());
            fees.push(fill.fee.clone());
            match fill.side { Side::Buy => yes.push(fill.qty.clone()), Side::Sell => no.push(fill.qty.clone()) }
        }
        equal(Coordinate::Cash, &sum_postings(&principal), &statement.total_traded)?;
        equal(Coordinate::Cash, &sum_postings(&fees), &statement.fees_paid)?;
        let yes = sum_postings(&yes);
        let no = sum_postings(&no);
        let mut paired = Vec::new();
        for posting in ledger.posting_inputs.values().filter(|posting|
            posting.kind == "paired_collateral_step" && posting.listing == statement.listing) {
            self.collateral_step(ledger, posting)?;
            paired.push(ledger.postings.get(&posting.posting_id).ok_or_else(missing)?.amount.clone());
        }
        let paired = sum_postings(&paired);
        let mut report = PostingInputs { occurrence_id: statement.occurrence_id, record_id: statement.record_id.clone(),
            posting_id: statement.record_id.clone(), kind: "paired_collateral".to_owned(), listing: statement.listing.clone(),
            inputs: vec![("yes_count".to_owned(), yes.clone()), ("no_count".to_owned(), no.clone())],
            effective_at: Some(statement.updated_at.clone()), order_id: None };
        self.check_statement_expression(&ledger.origin, &report, &paired)?;
        report.kind = "closed_position_cash_report".to_owned();
        report.inputs = vec![("total_traded".to_owned(), statement.total_traded.clone()),
            ("realized_pnl".to_owned(), statement.realized_pnl.clone()), ("paired_collateral".to_owned(), paired)];
        if conservation_admits(&compare_amounts(Coordinate::Position, &yes, &no)) {
            // Every remaining claim was already offset. Its automatic pair exchange occurred
            // at the original execution clock, not at the later public outcome determination.
            return self.check_statement_expression(&ledger.origin, &report, &Q::zero());
        }
        let fix = self.payout_fix(&statement.listing).ok_or_else(missing)?;
        if fix.preliminary || fix.disputed || !self.source_lineages().values().any(|lineage|
            lineage.revisions.iter().any(|revision| revision.record == fix.record && revision.has_body()
                && revision.version.source.id().registry() == b"venue-frame")) { return Err(missing()); }
        let (paid_at, _) = self.native_settlement_clock(&ledger.origin, &statement.listing)
            .ok_or_else(missing)?;
        let outcome = PostingInputs { kind: "settlement_cash".to_owned(),
            inputs: vec![("yes_count".to_owned(), yes.clone()), ("no_count".to_owned(), no.clone()),
                ("settlement_price".to_owned(), fix.value.clone())], ..report.clone() };
        if self.check_statement_expression(&ledger.origin, &outcome, &Q::zero()).is_ok() {
            // The final claim owes no cash. The source position update and public settlement
            // publication are separate clocks; neither is invented as a nonzero cash receipt.
            return self.check_statement_expression(&ledger.origin, &report, &Q::zero());
        }
        if paid_at.ticks_ns() != statement.updated_at.ticks_ns() { return Err(missing()); }
        let mut settlements = ledger.posting_inputs.values().filter(|posting|
            posting.kind == "settlement_cash" && posting.listing == statement.listing);
        let settlement = settlements.next().ok_or_else(missing)?;
        if settlements.next().is_some() || settlement.effective_at.as_ref().is_none_or(|at|
            at.ticks_ns() != statement.updated_at.ticks_ns()) { return Err(missing()); }
        equal(Coordinate::Cash, &fix.value, input(settlement, "settlement_price").ok_or_else(missing)?)?;
        equal(Coordinate::Position, &yes, input(settlement, "yes_count").ok_or_else(missing)?)?;
        equal(Coordinate::Position, &no, input(settlement, "no_count").ok_or_else(missing)?)?;
        self.check_statement_expression(&ledger.origin, &report,
            &ledger.postings.get(&settlement.posting_id).ok_or_else(missing)?.amount)
    }

    fn check_statement_expression(&self, origin: &str, inputs: &PostingInputs, amount: &Q) -> Result<(), Verdict<Q>> {
        let (occurrence, term, _) = self.bind_posting_inputs(origin, inputs).ok_or_else(missing)?;
        let verdict = check_posting_term(&TermPosting { occurrence_id: occurrence.id, term_id: term.id,
            amount: amount.clone() }, &occurrence, &term);
        if conservation_admits(&verdict) { Ok(()) } else { Err(verdict) }
    }
}
