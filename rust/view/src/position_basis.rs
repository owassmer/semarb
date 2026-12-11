//! A source-defined position basis reconstructed from the complete native intent history.
//! This is a claim coordinate, separate from cash, collateral and a market price.

use exact::conservation::{compare_amounts, conservation_admits, sum_postings, Coordinate};
use exact::name::Agreement;
use exact::num::Q;
use exact::schema::SourceVersion;

use crate::{PostingInputs, View};

#[derive(Clone)]
pub struct PositionBasis {
    pub quantity: Q,
    pub attestation_cut: u64,
    pub sources: Vec<SourceVersion>,
    pub occurrence_ids: Vec<u64>,
}

impl View {
    /// Apply the declared basis law to each original execution intent. Native position
    /// closure does not erase a basis: without a separate discharge law its value must
    /// already be zero at that closure, including every possible equal-clock ordering.
    pub fn position_basis(&self, origin: &str, account: &str, listing: &Agreement, posting_kind: &str)
        -> Option<PositionBasis>
    {
        if !conservation_admits(&self.check_account_positions(origin, account)) { return None; }
        let ledger = self.account_positions(origin, account)?;
        let cut = ledger.covered_inventory_cut?;
        if ledger.inventory_cut != Some(cut) { return None; }
        let mut result = PositionBasis { quantity: Q::zero(), attestation_cut: cut,
            sources: ledger.coverage_sources.clone(), occurrence_ids: Vec::new() };
        let mut executions = Vec::new();
        let mut closures = Vec::new();
        for input in ledger.posting_inputs.values().filter(|input| input.listing == *listing) {
            match input.kind.as_str() {
                "execution_position" => {
                    let effective = input.effective_at.as_ref()?;
                    let mut principals = self.accounts().values().filter(|cash|
                        cash.origin == origin && cash.account == account).flat_map(|cash|
                            cash.posting_inputs.values().filter(|principal|
                                principal.kind == "execution_principal" && principal.record_id == input.record_id
                                    && principal.listing == *listing).map(move |principal| (cash, principal)));
                    let (cash, principal) = principals.next()?;
                    if principals.next().is_some() || principal.inputs != input.inputs
                        || principal.effective_at.as_ref() != Some(effective) { return None; }
                    let amount = &cash.postings.get(&principal.posting_id)?.amount;
                    if !conservation_admits(&self.check_recorded_posting(cash, &principal.posting_id, amount)) { return None; }
                    let mut basis = input.clone();
                    basis.kind = posting_kind.to_owned();
                    let (occurrence, term, source) = self.bind_posting_inputs(origin, &basis)?;
                    let value = term.expression.eval(&occurrence);
                    executions.push((effective, value));
                    if !result.sources.contains(&source) { result.sources.push(source); }
                }
                "settlement_position" => closures.push(input.effective_at.as_ref()?),
                _ => return None,
            }
            result.occurrence_ids.push(input.occurrence_id);
            let sources = ledger.occurrence_sources.get(&input.occurrence_id)?;
            let mut retained = false;
            for source in sources.iter().filter(|source| source.record_id == input.record_id) {
                if !self.has_retained_source(&source.source) { return None; }
                retained = true;
                if !result.sources.contains(&source.source) { result.sources.push(source.source.clone()); }
            }
            if !retained { return None; }
        }
        // Selecting the declaration also defines the empty-history coordinate. No artificial
        // occurrence is emitted or evaluated for a listing absent from the complete history.
        if executions.is_empty() {
            let context = PostingInputs { occurrence_id: 0, record_id: String::new(), posting_id: String::new(),
                kind: posting_kind.to_owned(), listing: listing.clone(), inputs: Vec::new(),
                effective_at: ledger.inventory_stamp.map(|stamp| crate::terms::utc_from_wall_ns(stamp.wall_ns)), order_id: None };
            let declaration = match self.posting_formula(origin, &context) {
                Ok(Some(declaration)) => declaration, Ok(None) | Err(_) => return None,
            };
            let source = self.retained_governing_source(declaration)?;
            if !result.sources.contains(&source) { result.sources.push(source); }
        }
        for closed_at in closures {
            if executions.iter().any(|(at, value)| *at == closed_at && !value.is_zero()) { return None; }
            let before: Vec<_> = executions.iter().filter(|(at, _)| at.strictly_before(closed_at))
                .map(|(_, value)| value.clone()).collect();
            if !conservation_admits(&compare_amounts(Coordinate::Position, &sum_postings(&before), &Q::zero())) { return None; }
        }
        result.quantity = sum_postings(&executions.into_iter().map(|(_, value)| value).collect::<Vec<_>>());
        if result.sources.iter().any(|source| !self.has_retained_source(source)) { return None; }
        Some(result)
    }
}
