//! Custody identity joined through original issuer transactions and authenticated inventories.
//! A desk account name or balance size supplies no evidence of its capital environment.

use exact::certificate::Verdict;
use exact::name::{Agreement, Asset};
use exact::schema::SourceVersion;

use crate::{AccountLedger, CustodyAccount, View};

pub struct CapitalAccountIdentity {
    pub clearing_account: Agreement,
    pub capital_environment: Agreement,
    pub attestation_cut: u64,
    pub source_stamp: crate::Stamp,
    pub sources: Vec<SourceVersion>,
}

/// An original native subaccount balance observed later, whose last-change clock and complete
/// history establish the same component at an earlier aggregate attestation.
pub struct BalanceComponentScope {
    pub original: crate::BalanceComponentRecord,
    pub clearing_account: Agreement,
    pub attestation_cut: u64,
    pub sources: Vec<SourceVersion>,
}

impl View {
    /// Native account coordinates and an independently delivered issuer confirmation identify
    /// the same completed keeper transfer. The full original acquisition still owns the cut;
    /// a receipt identifies its occurrence, not every balance on a venue.
    fn native_capital_identity(&self, ledger: &AccountLedger) -> Option<CapitalAccountIdentity> {
        if !ledger.conflicts.is_empty() { return None; }
        let cut = ledger.attested_cut?;
        let stamp = ledger.attested_stamp?;
        let attestation = ledger.attestation_sources.get(&cut)?;
        let completion = ledger.inception_completions.get(&ledger.active_inception_completion?)?;
        if completion.attestation_cut != cut || completion.sources.is_empty()
            || !self.has_retained_source(attestation)
            || completion.sources.iter().any(|source| !self.has_retained_source(source)) { return None; }
        let mut scopes = ledger.native_account_scopes.values();
        let identity = scopes.next()?;
        if scopes.any(|other| other.owner != identity.owner || other.account != identity.account
            || other.subaccount != identity.subaccount) { return None; }
        let mut identity_sources = Vec::new();
        for scope in ledger.native_account_scopes.values() {
            let sources = ledger.occurrence_sources.get(&scope.occurrence_id)?;
            let original = sources.iter().find(|source| source.record_id == scope.record_id
                && source.source.source.id().registry() == b"venue-frame"
                && source.source_observed_cut <= completion.first_received_cut
                && self.has_retained_source(&source.source))?;
            if !identity_sources.contains(&original.source) { identity_sources.push(original.source.clone()); }
        }
        let at = crate::terms::utc_from_wall_ns(stamp.wall_ns);
        let mut result: Option<CapitalAccountIdentity> = None;
        for receipt in ledger.issuer_transfer_receipts.values() {
            if at.strictly_before(&receipt.issued_at) { continue; }
            let originals = ledger.occurrence_sources.get(&receipt.occurrence_id)?;
            if ![b"mailbox-response".as_slice(), b"issuer-email".as_slice()].iter().all(|registry|
                originals.iter().any(|source| source.record_id == receipt.record_id
                    && source.source.source.id().registry() == *registry
                    && self.has_retained_source(&source.source))) { return None; }
            let mut inputs = ledger.posting_inputs.values().filter(|input|
                input.kind == "cash_transfer" && input.record_id == receipt.transfer_id);
            let Some(input) = inputs.next() else { continue; };
            if inputs.next().is_some() { return None; }
            let effective = input.effective_at.as_ref()?;
            if at.strictly_before(effective) || receipt.issued_at.strictly_before(effective) { return None; }
            let native = ledger.occurrence_sources.get(&input.occurrence_id)?.iter().find(|source|
                source.record_id == input.record_id && source.source.source.id().registry() == b"venue-frame"
                    && source.source_observed_cut <= completion.first_received_cut
                    && completion.sources.contains(&source.source) && self.has_retained_source(&source.source))?;
            let posting = ledger.postings.get(&input.posting_id)?;
            if !matches!(self.check_recorded_posting(ledger, &input.posting_id, &posting.amount), Verdict::Established { .. })
                || !matches!(self.check_recorded_posting(ledger, &input.posting_id, &receipt.amount), Verdict::Established { .. }) {
                return None;
            }
            if result.as_ref().is_some_and(|previous| previous.capital_environment != receipt.capital_environment) { return None; }
            let term = ledger.posting_terms.get(&input.posting_id)?;
            let (_, source) = ledger.published_posting_terms.get(&term.term_id)?;
            let mut sources = completion.sources.clone();
            for source in identity_sources.iter().chain([attestation, &native.source, source])
                .chain(originals.iter().map(|original| &original.source)) {
                if !sources.contains(source) { sources.push(source.clone()); }
            }
            if sources.iter().any(|source| !self.has_retained_source(source)) { return None; }
            result = Some(CapitalAccountIdentity { clearing_account: identity.account.clone(),
                capital_environment: receipt.capital_environment.clone(), attestation_cut: cut,
                source_stamp: stamp, sources });
        }
        result
    }

    /// Scope comes from the original native subaccount inventory and account identity. The
    /// later receipt is never rewritten as an earlier observation, and amount equality alone
    /// cannot establish the correspondence.
    pub fn account_scoped_balance_components(&self, origin: &str, account: &str, asset: &Asset)
        -> Option<Vec<BalanceComponentScope>>
    {
        let ledger = self.account(origin, account, asset)?;
        if !matches!(self.check_account_conservation(origin, account), Verdict::Established { .. }) { return None; }
        let identity = self.account_capital_identity(origin, account, asset)?;
        let native = ledger.native_account_scopes.values().find(|scope| scope.account == identity.clearing_account)?;
        let subaccount = native.subaccount.as_ref()?;
        let completion = ledger.inception_completions.get(&ledger.active_inception_completion?)?;
        let at = crate::terms::utc_from_wall_ns(identity.source_stamp.wall_ns);
        let mut inventories = ledger.balance_component_inventories.iter().filter(|(_, cut, _)|
            *cut >= identity.attestation_cut && *cut <= completion.first_received_cut);
        let (inventory, inventory_cut, inventory_stamp) = inventories.next()?;
        // Distinct native observations retain their own inventories. More than one is only
        // usable when each independently reports the identical component membership and values.
        if inventories.any(|(other, _, _)| other.members != inventory.members) { return None; }
        let inventory_sources = ledger.occurrence_sources.get(&inventory.occurrence_id)?;
        let original = inventory_sources.iter().find(|source| source.record_id == inventory.record_id
            && source.source.source.id().registry() == b"venue-frame" && source.source_observed_cut == *inventory_cut
            && self.has_retained_source(&source.source))?;
        if inventory.members.is_empty() { return None; }
        let mut members = std::collections::BTreeSet::new();
        let mut result = Vec::new();
        for member in &inventory.members {
            if !members.insert(*member) { return None; }
            let mut rows = ledger.balance_components.values().flatten().filter(|record|
                record.component.occurrence_id == *member && record.cut == *inventory_cut
                    && record.stamp == *inventory_stamp);
            let record = rows.next()?;
            if rows.next().is_some() { return None; }
            if record.component.subaccount.as_ref() != Some(subaccount) { continue; }
            let updated = record.component.updated_at.as_ref()?;
            if at.strictly_before(updated) { return None; }
            if !ledger.occurrence_sources.get(member).is_some_and(|sources| sources.iter().any(|source|
                source.record_id == record.component.record_id && source.source == original.source
                    && self.has_retained_source(&source.source))) { return None; }
            // A contradictory later observation cannot disappear merely because an earlier
            // candidate made the desired amount. All source clocks retain their real meaning.
            if ledger.balance_components.values().flatten().any(|other|
                other.component.component == record.component.component && other.cut != record.cut
                    && other.component.updated_at.as_ref().is_some_and(|other_at| !at.strictly_before(other_at))
                    && other.component.amount != record.component.amount) { return None; }
            let mut sources = identity.sources.clone();
            for source in [&original.source].into_iter().chain(completion.sources.iter()) {
                if !sources.contains(source) { sources.push(source.clone()); }
            }
            result.push(BalanceComponentScope { original: record.clone(), clearing_account: identity.clearing_account.clone(),
                attestation_cut: identity.attestation_cut, sources });
        }
        if result.is_empty() { return None; }
        // The completed native union covers every cash cause. Any transition after the
        // earlier balance invalidates this unchanged-state bridge even if it later reverses.
        let through = crate::terms::utc_from_wall_ns(inventory_stamp.wall_ns);
        for posting in ledger.postings.values() {
            let effective = posting.effective_at.as_ref()?;
            if at.strictly_before(effective) && !through.strictly_before(effective) { return None; }
        }
        if let Some(positions) = self.account_positions(origin, account) {
            for input in positions.posting_inputs.values() {
                let effective = input.effective_at.as_ref()?;
                if at.strictly_before(effective) && !through.strictly_before(effective) { return None; }
            }
        }
        let total = exact::conservation::sum_postings(&result.iter().map(|scope|
            scope.original.component.amount.clone()).collect::<Vec<_>>());
        if !matches!(exact::conservation::compare_amounts(exact::conservation::Coordinate::Cash,
            &total, ledger.attested_total_cash.as_ref()?), Verdict::Established { .. }) { return None; }
        Some(result)
    }

    /// Components observed in this exact aggregate balance response. A later component
    /// observation cannot be silently mixed into the older total, even if amounts coincide.
    pub fn account_balance_components(&self, origin: &str, account: &str, asset: &Asset)
        -> Option<Vec<crate::BalanceComponentRecord>>
    {
        let ledger = self.account(origin, account, asset)?;
        if !ledger.conflicts.is_empty() { return None; }
        let cut = ledger.attested_cut?;
        let source = ledger.attestation_sources.get(&cut)?;
        if !self.has_retained_source(source) { return None; }
        let mut components = Vec::new();
        for records in ledger.balance_components.values() {
            let mut at_cut = records.iter().filter(|record| record.cut == cut
                && ledger.attested_stamp == Some(record.stamp));
            let Some(record) = at_cut.next() else { continue; };
            if at_cut.next().is_some() || !ledger.occurrence_sources.get(&record.component.occurrence_id)
                .is_some_and(|sources| sources.iter().any(|native| native.record_id == record.component.record_id
                    && native.source == *source && self.has_retained_source(&native.source))) { return None; }
            components.push(record.clone());
        }
        if components.is_empty() { return None; }
        let total = exact::conservation::sum_postings(&components.iter()
            .map(|record| record.component.amount.clone()).collect::<Vec<_>>());
        if !matches!(exact::conservation::compare_amounts(exact::conservation::Coordinate::Cash,
            &total, ledger.attested_total_cash.as_ref()?), Verdict::Established { .. }) { return None; }
        Some(components)
    }

    pub(crate) fn custody_identity<'a>(&self, ledger: &'a AccountLedger) -> Option<&'a CustodyAccount> {
        if !ledger.conflicts.is_empty() { return None; }
        let cut = ledger.attested_cut?;
        let attestation = ledger.attestation_sources.get(&cut)?;
        let mut candidates = ledger.custody_accounts.iter().filter(|identity|
            identity.source_cut == cut && ledger.attested_stamp == Some(identity.source_stamp)
                && !identity.sources.is_empty() && identity.inventory_source.digest == attestation.digest
                && self.has_retained_source(&identity.inventory_source)
                && identity.sources.iter().all(|source| self.has_retained_source(source)));
        let identity = candidates.next()?;
        if candidates.any(|other| other.identity != identity.identity
            || other.inventory_source != identity.inventory_source) { return None; }
        Some(identity)
    }

    /// Establish this exact balance pool's custody scope through a completed issuer transaction,
    /// both independently checked wallet legs and the same authenticated wallet inventory.
    /// An FCM balance or a later unrelated attestation is not part of that inventory cut.
    pub fn account_capital_identity(&self, origin: &str, account: &str, asset: &Asset)
        -> Option<CapitalAccountIdentity>
    {
        let target = self.account(origin, account, asset)?;
        if target.custody_accounts.is_empty() { return self.native_capital_identity(target); }
        let target_identity = self.custody_identity(target)?;
        let mut result: Option<CapitalAccountIdentity> = None;
        for base in self.accounts().values().filter(|ledger| ledger.origin == origin && ledger.account == account) {
            let Some(identity) = self.custody_identity(base).filter(|identity|
                identity.inventory_source == target_identity.inventory_source
                    && identity.source_cut == target_identity.source_cut) else { continue; };
            for quote in base.issuer_trade_quotes.values().filter(|quote| quote.wallet == identity.identity) {
                let mut native_records = base.wallet_trade_postings.values().filter(|posting|
                    posting.record_id == quote.transaction_id && posting.wallet.as_ref() == Some(&quote.wallet));
                let Some(native) = native_records.next() else { continue; };
                if native_records.next().is_some() { return None; }
                let Some(trade) = self.quoted_trade_for_posting(base, native) else { continue; };
                let Some(base_posting) = base.postings.get(&native.posting_id) else { continue; };
                if !matches!(self.check_recorded_posting(base, &native.posting_id, &base_posting.amount), Verdict::Established { .. }) {
                    continue;
                }
                let Some(cash) = self.account(origin, account, &trade.cash.asset) else { continue; };
                let Some(cash_identity) = self.custody_identity(cash).filter(|cash_identity|
                    cash_identity.inventory_source == identity.inventory_source
                        && cash_identity.source_cut == identity.source_cut) else { continue; };
                let mut counterparts = cash.wallet_trade_postings.values().filter(|posting|
                    posting.operation_id == native.operation_id && posting.wallet.as_ref() == Some(&cash_identity.identity));
                let Some(counterpart) = counterparts.next() else { continue; };
                if counterparts.next().is_some() { return None; }
                let Some(cash_posting) = cash.postings.get(&counterpart.posting_id) else { continue; };
                if !matches!(self.check_recorded_posting(cash, &counterpart.posting_id, &cash_posting.amount), Verdict::Established { .. }) {
                    continue;
                }
                if result.as_ref().is_some_and(|previous| previous.capital_environment != quote.capital_environment) { return None; }
                let mut sources = target_identity.sources.clone();
                for source in [&target_identity.inventory_source, &identity.inventory_source, &cash_identity.inventory_source]
                    .into_iter().chain(base.occurrence_sources.get(&quote.occurrence_id).into_iter().flatten().map(|source| &source.source))
                    .chain(base.occurrence_sources.get(&native.occurrence_id).into_iter().flatten().map(|source| &source.source))
                    .chain(cash.occurrence_sources.get(&counterpart.occurrence_id).into_iter().flatten().map(|source| &source.source)) {
                    if !sources.contains(source) { sources.push(source.clone()); }
                }
                for (ledger, id) in [(base, &native.posting_id), (cash, &counterpart.posting_id)] {
                    let term = ledger.posting_terms.get(id).and_then(|cause| ledger.published_posting_terms.get(&cause.term_id));
                    let (_, source) = term?;
                    if !sources.contains(source) { sources.push(source.clone()); }
                }
                if sources.iter().any(|source| !self.has_retained_source(source)) { continue; }
                result = Some(CapitalAccountIdentity { clearing_account: target_identity.identity.clone(),
                    capital_environment: quote.capital_environment.clone(), attestation_cut: target_identity.source_cut,
                    source_stamp: target_identity.source_stamp, sources });
            }
        }
        result
    }
}
