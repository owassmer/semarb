//! Completed custody movements preserve the continuing asset claim and its original owner.
//! A native wallet assessment is distinct from displayed conversion terms and spendable cash.

use exact::certificate::Verdict;
use exact::name::{Agreement, Asset, Scoped};
use exact::num::Q;
use exact::schema::SourceVersion;

use crate::{AccountLedger, CustodyMovement, CustodyMovementKind, IssuerCustodyConversion, PostingInputs, View};

pub struct CustodyTransition {
    pub asset: Asset,
    pub movement: CustodyMovement,
    pub inputs: Option<PostingInputs>,
    pub receipt: Option<IssuerCustodyConversion>,
    pub sources: Vec<SourceVersion>,
    pub check: Verdict<Q>,
}

impl View {
    fn custody_conversion_receipt(&self, ledger: &AccountLedger, movement: &CustodyMovement)
        -> Option<IssuerCustodyConversion>
    {
        let mut found: Option<IssuerCustodyConversion> = None;
        for account in self.accounts().values().filter(|account|
            account.origin == ledger.origin && account.account == ledger.account) {
            for receipt in account.issuer_custody_conversions.values().filter(|receipt|
                receipt.wallet == movement.wallet && receipt.native_type == movement.native_type
                    && !receipt.issued_at.strictly_before(&movement.effective_at)) {
                let sources = account.occurrence_sources.get(&receipt.occurrence_id)?;
                if ![b"mailbox-response".as_slice(), b"issuer-email".as_slice()].iter().all(|registry|
                    sources.iter().any(|source| source.record_id == receipt.record_id
                        && source.source.source.id().registry() == *registry && self.has_retained_source(&source.source))) {
                    return None;
                }
                // This is uniqueness in the complete native operation universe for the
                // independently identified wallet, not an amount/time proximity match.
                let mut operations = ledger.custody_movements.values().filter(|candidate|
                    candidate.kind == CustodyMovementKind::Conversion && candidate.wallet == receipt.wallet
                        && candidate.native_type == receipt.native_type
                        && !receipt.issued_at.strictly_before(&candidate.effective_at));
                if operations.next() != Some(movement) || operations.next().is_some() { return None; }
                if found.as_ref().is_some_and(|previous| previous.input_asset != receipt.input_asset
                    || previous.displayed_input != receipt.displayed_input
                    || previous.displayed_output != receipt.displayed_output) { return None; }
                found = Some(receipt.clone());
            }
        }
        found
    }

    pub fn completed_custody_inputs(&self, ledger: &AccountLedger, movement: &CustodyMovement)
        -> Option<PostingInputs>
    {
        let identity = self.custody_identity(ledger)?;
        let completion = ledger.inception_completions.get(&ledger.active_inception_completion?)?;
        if identity.identity != movement.wallet || completion.attestation_cut != identity.source_cut
            || completion.sources.is_empty() || completion.sources.iter().any(|source| !self.has_retained_source(source))
            || !ledger.occurrence_sources.get(&movement.occurrence_id).is_some_and(|sources|
                sources.iter().any(|source| source.record_id == movement.record_id
                    && source.source.source.id().registry() == b"venue-frame"
                    && completion.sources.contains(&source.source) && self.has_retained_source(&source.source))) { return None; }
        let kind = match movement.kind {
            CustodyMovementKind::Transfer => "custody_transfer_assessment",
            CustodyMovementKind::Conversion => {
                self.custody_conversion_receipt(ledger, movement)?;
                "custody_conversion_assessment"
            }
        };
        Some(PostingInputs { occurrence_id: movement.occurrence_id, record_id: movement.record_id.clone(),
            posting_id: movement.posting_id.clone(), kind: kind.to_owned(),
            listing: Agreement::of(Scoped::of(b"custody operation", movement.record_id.as_bytes())),
            inputs: vec![("assessed_quantity".to_owned(), movement.assessed_quantity.clone())],
            effective_at: Some(movement.effective_at.clone()), order_id: None })
    }

    /// Every native wallet movement is returned with its custody meaning and current check. The caller must
    /// retain the staked or wrapped entitlement and any unresolved exact counterpart; a zero
    /// current spot position does not discharge a continuing custody claim.
    pub fn custody_transitions(&self, origin: &str, account: &str) -> Vec<CustodyTransition> {
        let mut result = Vec::new();
        for ledger in self.accounts().values().filter(|ledger| ledger.origin == origin && ledger.account == account) {
            for movement in ledger.custody_movements.values() {
                let inputs = self.completed_custody_inputs(ledger, movement);
                let receipt = match movement.kind { CustodyMovementKind::Transfer => None,
                    CustodyMovementKind::Conversion => self.custody_conversion_receipt(ledger, movement) };
                let mut sources: Vec<_> = ledger.occurrence_sources.get(&movement.occurrence_id)
                    .into_iter().flatten().map(|source| source.source.clone()).collect();
                if let Some(completion) = ledger.active_inception_completion.and_then(|id| ledger.inception_completions.get(&id)) {
                    for source in &completion.sources { if !sources.contains(source) { sources.push(source.clone()); } }
                }
                if let Some((_, _, source)) = inputs.as_ref().and_then(|inputs| self.bind_posting_inputs(origin, inputs)) {
                    if !sources.contains(&source) { sources.push(source); }
                }
                if let Some(receipt) = &receipt {
                    for issuer in self.accounts().values().filter(|issuer| issuer.origin == origin && issuer.account == account) {
                        for source in issuer.occurrence_sources.get(&receipt.occurrence_id).into_iter().flatten() {
                            if !sources.contains(&source.source) { sources.push(source.source.clone()); }
                        }
                    }
                }
                let check = match ledger.postings.get(&movement.posting_id) {
                    Some(posting) => self.check_recorded_posting(ledger, &movement.posting_id, &posting.amount),
                    None => Verdict::Rejected { reason: exact::certificate::RejectReason::PostingTermMissing },
                };
                result.push(CustodyTransition { asset: ledger.asset.clone(), movement: movement.clone(), inputs, receipt, sources, check });
            }
        }
        result
    }
}
