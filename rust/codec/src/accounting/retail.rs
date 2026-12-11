//! Join completed individually quoted trades to their native wallet movements.
//! Expected cash is evaluated only by the ordinary exact PostingTerm interpreter.

use exact::name::{Agreement, Scoped};
use exact::num::Q;
use exact::schema::Side;
use view::{AccountFact, Event, PostingInputs, View};

pub(super) fn compile(view: &View) -> Vec<Event> {
    let mut events = Vec::new();
    for ledger in view.accounts().values() {
        for movement in ledger.custody_movements.values() {
            if ledger.posting_inputs.contains_key(&movement.posting_id) { continue; }
            let Some(inputs) = view.completed_custody_inputs(ledger, movement) else { continue; };
            let Some((occurrence, term, source)) = super::compile_one(view, &ledger.origin, &inputs) else { continue; };
            let term_id = term.id;
            events.extend([AccountFact::PostingInputs { posting: inputs }, AccountFact::Occurrence { occurrence },
                AccountFact::PostingTerm { term, source }, AccountFact::PostingCause { posting_id: movement.posting_id.clone(),
                    occurrence_id: movement.occurrence_id, term_id, order_id: None }].into_iter().map(|fact|
                        Event::AccountEvidence { origin: ledger.origin.clone(), account: ledger.account.clone(),
                            asset: ledger.asset.clone(), fact }));
        }
        for posting in ledger.wallet_trade_postings.values() {
            if ledger.posting_inputs.contains_key(&posting.posting_id) { continue; }
            let inputs = if let Some(trade) = view.quoted_trade_for_posting(ledger, posting) {
            let direction = match trade.side { Side::Buy => Q::one(), Side::Sell => Q::one().neg() };
            let (kind, inputs) = if ledger.asset == trade.cash.asset {
                match &trade.cash.breakdown {
                    Some(breakdown) => ("retail_quote", vec![("subtotal".to_owned(), breakdown.subtotal.clone()),
                        ("operation_fee".to_owned(), breakdown.fee.clone()),
                        ("trade_direction".to_owned(), direction)]),
                    None => ("retail_quote_inclusive", vec![("total".to_owned(), trade.cash.total.clone()),
                        ("trade_direction".to_owned(), direction)]),
                }
            } else if ledger.asset == trade.base_asset {
                ("retail_quantity", vec![("quantity".to_owned(), trade.quantity.clone()),
                    ("trade_direction".to_owned(), direction)])
            } else { continue; };
            PostingInputs {
                occurrence_id: posting.occurrence_id, record_id: posting.record_id.clone(),
                posting_id: posting.posting_id.clone(), kind: kind.to_owned(),
                listing: Agreement::of(Scoped::of(b"retail operation", trade.operation_id.as_bytes())),
                inputs, effective_at: Some(posting.effective_at.clone()), order_id: Some(trade.operation_id.clone()),
            }
            } else {
                let Some(inputs) = view.completed_exchange_inputs(ledger, posting) else { continue; };
                inputs
            };
            let Some((occurrence, term, source)) = super::compile_one(view, &ledger.origin, &inputs)
                else { continue; };
            let term_id = term.id;
            let facts = vec![AccountFact::PostingInputs { posting: inputs },
                AccountFact::Occurrence { occurrence }, AccountFact::PostingTerm { term, source },
                AccountFact::PostingCause { posting_id: posting.posting_id.clone(),
                    occurrence_id: posting.occurrence_id, term_id, order_id: Some(posting.operation_id.clone()) }];
            events.extend(facts.into_iter().map(|fact| Event::AccountEvidence {
                origin: ledger.origin.clone(), account: ledger.account.clone(), asset: ledger.asset.clone(), fact,
            }));
        }
    }
    events
}
