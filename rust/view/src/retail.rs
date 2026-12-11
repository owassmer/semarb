//! Historical completed exchange assessments. Native operation membership and custody
//! evidence are separate from an individually disclosed quote or prospective pricing rule.

use exact::name::{Agreement, Scoped};
use crate::{AccountLedger, PostingInputs, View, WalletTradePosting};

impl View {
    /// A completed two-asset conversion is the complete pair in the issuer's authenticated
    /// wallet history. Amounts keep their original units; no exchange rate or fee allocation
    /// is inferred. A wallet page or a lone transaction cannot establish the operation.
    pub fn completed_exchange_inputs(&self, ledger: &AccountLedger, posting: &WalletTradePosting)
        -> Option<PostingInputs>
    {
        let quantity = posting.assessed_quantity.as_ref()?;
        let owner = self.custody_identity(ledger)?;
        if posting.wallet.as_ref() != Some(&owner.identity) { return None; }
        let completion_id = ledger.active_inception_completion?;
        let completion = ledger.inception_completions.get(&completion_id)?;
        if completion.attestation_cut != owner.source_cut || completion.sources.is_empty()
            || completion.sources.iter().any(|source| !self.has_retained_source(source)) { return None; }
        let mut members = Vec::new();
        for candidate in self.accounts().values().filter(|candidate|
            candidate.origin == ledger.origin && candidate.account == ledger.account) {
            for native in candidate.wallet_trade_postings.values().filter(|native|
                native.operation_id == posting.operation_id) {
                let assessment = native.assessed_quantity.as_ref()?;
                let identity = self.custody_identity(candidate)?;
                if native.wallet.as_ref() != Some(&identity.identity)
                    || identity.inventory_source != owner.inventory_source
                    || identity.source_cut != owner.source_cut
                    || candidate.active_inception_completion != Some(completion_id)
                    || !candidate.occurrence_sources.get(&native.occurrence_id).is_some_and(|sources|
                        sources.iter().any(|source| source.record_id == native.record_id
                            && self.has_retained_source(&source.source))) { return None; }
                members.push((candidate, native, assessment));
            }
        }
        let [(left, first, debit), (right, second, credit)] = members.as_slice() else { return None; };
        if left.asset == right.asset || first.record_id == second.record_id
            || debit.is_zero() || credit.is_zero() || debit.is_positive() == credit.is_positive()
            || !members.iter().any(|(candidate, native, _)|
                candidate.asset == ledger.asset && native == &posting) { return None; }
        Some(PostingInputs {
            occurrence_id: posting.occurrence_id, record_id: posting.record_id.clone(),
            posting_id: posting.posting_id.clone(), kind: "completed_exchange_assessment".to_owned(),
            listing: Agreement::of(Scoped::of(b"retail operation", posting.operation_id.as_bytes())),
            inputs: vec![("assessed_quantity".to_owned(), quantity.clone())],
            effective_at: Some(posting.effective_at.clone()), order_id: Some(posting.operation_id.clone()),
        })
    }

    /// Presence is distinct from successful quote resolution: conflicting independent quotes
    /// cannot disappear into the weaker historical assessment route.
    pub(crate) fn has_quote_for_operation(&self, ledger: &AccountLedger, posting: &WalletTradePosting) -> bool {
        self.accounts().values().filter(|candidate|
            candidate.origin == ledger.origin && candidate.account == ledger.account).any(|candidate| {
                candidate.quoted_trades.contains_key(&posting.operation_id)
                    || candidate.issuer_trade_quotes.values().any(|quote|
                        candidate.wallet_trade_postings.values().any(|native|
                            native.record_id == quote.transaction_id
                                && native.wallet.as_ref() == Some(&quote.wallet)
                                && native.operation_id == posting.operation_id))
            })
    }
}
