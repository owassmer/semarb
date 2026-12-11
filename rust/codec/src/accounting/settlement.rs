//! Closed-position statements join native executions to separately published outcomes.
//! Collateral offsets occur at their causing execution clock, independently of settlement.

use exact::certificate::Verdict;
use exact::conservation::{compare_amounts, sum_postings, Coordinate};
use exact::name::Agreement;
use exact::num::Q;
use exact::schema::{ParamValue, Side, SourceVersion};
use view::{AccountFact, AccountLedger, Event, FillRecord, PositionFact, PostingInputs, View};

fn equal(coordinate: Coordinate, computed: &Q, stated: &Q) -> bool {
    matches!(compare_amounts(coordinate, computed, stated), Verdict::Established { .. })
}

fn input(posting: &PostingInputs, name: &str) -> Option<Q> {
    let mut values = posting.inputs.iter().filter(|(field,_)| field == name);
    let value = values.next()?.1.clone();
    if values.next().is_some() { None } else { Some(value) }
}

fn native_sources(view: &View, ledger: &AccountLedger, occurrence: u64, record: &str) -> Option<Vec<SourceVersion>> {
    let sources = ledger.occurrence_sources.get(&occurrence)?;
    let retained: Vec<_> = sources.iter().filter(|source| source.record_id == record
        && view.has_retained_source(&source.source)).map(|source| source.source.clone()).collect();
    if retained.is_empty() { None } else { Some(retained) }
}

fn executions<'a>(view: &View, ledger: &'a AccountLedger, listing: &Agreement)
    -> Option<Vec<(&'a FillRecord, &'a PostingInputs, Vec<SourceVersion>)>>
{
    let mut fills = Vec::new();
    for fill in ledger.fills.values().filter(|fill| fill.listing == *listing) {
        let mut inputs = ledger.posting_inputs.values().filter(|posting| posting.kind == "execution_principal"
            && posting.record_id == fill.trade_id && posting.listing == *listing);
        let posting = inputs.next()?;
        if inputs.next().is_some() || posting.effective_at.is_none() { return None; }
        fills.push((fill,posting,native_sources(view,ledger,posting.occurrence_id,&posting.record_id)?));
    }
    fills.sort_by(|left,right| {
        let a = left.1.effective_at.as_ref().expect("native time checked");
        let b = right.1.effective_at.as_ref().expect("native time checked");
        match a.ticks_ns().compare(b.ticks_ns()) {
            exact::num::Cmp::Less => std::cmp::Ordering::Less,
            exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
            exact::num::Cmp::Equal => left.0.trade_id.cmp(&right.0.trade_id),
        }
    });
    Some(fills)
}

fn counts(fills: &[(&FillRecord,&PostingInputs,Vec<SourceVersion>)]) -> (Q,Q) {
    let yes = fills.iter().filter(|(fill,_,_)| fill.side == Side::Buy)
        .map(|(fill,_,_)| fill.qty.clone()).collect::<Vec<_>>();
    let no = fills.iter().filter(|(fill,_,_)| fill.side == Side::Sell)
        .map(|(fill,_,_)| fill.qty.clone()).collect::<Vec<_>>();
    (sum_postings(&yes),sum_postings(&no))
}

fn append_sources(into: &mut Vec<SourceVersion>, from: &[SourceVersion]) {
    for source in from { if !into.contains(source) { into.push(source.clone()); } }
}

fn cash(view: &View, ledger: &AccountLedger, posting: PostingInputs, amount: Q,
    sources: &[SourceVersion]) -> Option<Vec<Event>>
{
    let (occurrence,term,source) = super::compile_one(view,&ledger.origin,&posting)?;
    let id = posting.occurrence_id;
    let term_id = term.id;
    let mut facts = vec![AccountFact::Occurrence { occurrence }, AccountFact::PostingTerm { term,source },
        AccountFact::PostingCause { posting_id:posting.posting_id.clone(),occurrence_id:id,
            term_id,order_id:posting.order_id.clone() }];
    facts.extend(sources.iter().map(|source| AccountFact::OccurrenceSource {
        occurrence_id:id,record_id:posting.record_id.clone(),source:source.clone(),
    }));
    let mut events = vec![Event::CashPosting { origin:ledger.origin.clone(), account:ledger.account.clone(),
        asset:ledger.asset.clone(), posting_id:posting.posting_id.clone(),amount,kind:posting.kind.clone(),
        effective_at:posting.effective_at.clone() }];
    facts.push(AccountFact::PostingInputs { posting });
    events.extend(facts.into_iter().map(|fact| Event::AccountEvidence {
        origin:ledger.origin.clone(),account:ledger.account.clone(),asset:ledger.asset.clone(),fact,
    }));
    Some(events)
}

fn offsets(view: &View, ledger: &AccountLedger, listing: &Agreement,
    fills: &[(&FillRecord,&PostingInputs,Vec<SourceVersion>)], complete_sources: &[SourceVersion]) -> Vec<Event>
{
    let mut events = Vec::new();
    let mut begin = 0;
    while begin < fills.len() {
        let at = fills[begin].1.effective_at.as_ref().expect("native time checked");
        let mut end = begin + 1;
        while end < fills.len() && fills[end].1.effective_at.as_ref().expect("native time checked").ticks_ns() == at.ticks_ns() {
            end += 1;
        }
        let ids = fills[begin..end].iter().map(|(fill,_,_)| fill.trade_id.as_str()).collect::<Vec<_>>();
        let record_id = serde_json::to_string(&ids).expect("native identity strings serialize");
        let identity = super::identity(&[&ledger.origin,&ledger.account,"collateral-offset",&record_id]);
        let posting_id = format!("offset:{identity}");
        if !ledger.postings.contains_key(&posting_id) {
            let (before_yes,before_no) = counts(&fills[..begin]);
            let (after_yes,after_no) = counts(&fills[..end]);
            let posting = PostingInputs { occurrence_id:identity,record_id,posting_id,
                kind:"paired_collateral_step".to_owned(),listing:listing.clone(),
                inputs:vec![("before_yes".to_owned(),before_yes),("before_no".to_owned(),before_no),
                    ("after_yes".to_owned(),after_yes),("after_no".to_owned(),after_no)],
                effective_at:Some(at.clone()),order_id:None };
            if let Some((occurrence,term,_)) = super::compile_one(view,&ledger.origin,&posting) {
                let amount = term.expression.eval(&occurrence);
                let mut sources = complete_sources.to_vec();
                for (_,_,records) in &fills[..end] { append_sources(&mut sources,records); }
                if let Some(compiled) = cash(view,ledger,posting,amount,&sources) { events.extend(compiled); }
            }
        }
        begin = end;
    }
    events
}

fn position(view: &View, ledger: &AccountLedger, cash_input: &PostingInputs,
    sources: &[SourceVersion]) -> Option<Vec<Event>>
{
    let mut posting = cash_input.clone();
    posting.occurrence_id = super::identity(&[&ledger.origin,&ledger.account,"closed-position-discharge",&posting.record_id]);
    posting.posting_id = format!("closed-position:{}",posting.occurrence_id);
    posting.kind = "settlement_position".to_owned();
    posting.inputs.retain(|(name,_)| name != "settlement_price");
    if view.account_positions(&ledger.origin, &ledger.account).is_some_and(|positions|
        positions.posting_inputs.get(&posting.posting_id) == Some(&posting)) {
        return Some(Vec::new());
    }
    let (occurrence,term,source) = super::compile_one(view,&ledger.origin,&posting)?;
    let quantity = term.expression.eval(&occurrence);
    let mut facts = vec![PositionFact::Posting { listing:posting.listing.clone(),posting_id:posting.posting_id.clone(),quantity },
        PositionFact::PostingCause { listing:posting.listing.clone(),posting_id:posting.posting_id.clone(),
            occurrence_id:posting.occurrence_id,term_id:term.id },
        PositionFact::Occurrence { occurrence },PositionFact::PostingTerm { term,source }];
    facts.extend(sources.iter().map(|source| PositionFact::OccurrenceSource {
        occurrence_id:posting.occurrence_id,record_id:posting.record_id.clone(),source:source.clone(),
    }));
    facts.push(PositionFact::PostingInputs { posting });
    Some(facts.into_iter().map(|fact| Event::PositionEvidence {
        origin:ledger.origin.clone(),account:ledger.account.clone(),fact,
    }).collect())
}

pub(super) fn compile(view: &View) -> Vec<Event> {
    let mut events = Vec::new();
    for ledger in view.accounts().values() {
        // Native settlement statements explicitly report both gross outcome counts. A complete
        // quantity match permits the separately timed offset history to be reconstructed.
        for stated in ledger.posting_inputs.values().filter(|posting| posting.kind == "settlement_cash") {
            let Some(yes) = input(stated,"yes_count") else { continue; };
            let Some(no) = input(stated,"no_count") else { continue; };
            let Some(fills) = executions(view,ledger,&stated.listing) else { continue; };
            let (actual_yes,actual_no) = counts(&fills);
            if !equal(Coordinate::Position,&actual_yes,&yes) || !equal(Coordinate::Position,&actual_no,&no) { continue; }
            let Some(sources) = native_sources(view,ledger,stated.occurrence_id,&stated.record_id) else { continue; };
            events.extend(offsets(view,ledger,&stated.listing,&fills,&sources));
        }
        for statement in ledger.market_position_statements.values() {
            let Some(fills) = executions(view, ledger, &statement.listing) else { continue; };
            if !equal(Coordinate::Position, &statement.remaining_quantity, &Q::zero())
                || !equal(Coordinate::Cash, &statement.remaining_cost, &Q::zero())
                || fills.iter().any(|(_, posting, _)| posting.effective_at.as_ref().is_none_or(|at|
                    statement.updated_at.strictly_before(at))) { continue; }
            let principal: Option<Vec<_>> = fills.iter().map(|(_, posting, _)| ledger.postings.get(&posting.posting_id)
                .map(|posted| posted.amount.neg())).collect();
            let Some(principal) = principal else { continue; };
            let fees = fills.iter().map(|(fill, _, _)| fill.fee.clone()).collect::<Vec<_>>();
            if !equal(Coordinate::Cash, &sum_postings(&principal), &statement.total_traded)
                || !equal(Coordinate::Cash, &sum_postings(&fees), &statement.fees_paid) { continue; }
            let Some(mut sources) = native_sources(view, ledger, statement.occurrence_id, &statement.record_id) else { continue; };
            for (_, _, records) in &fills { append_sources(&mut sources, records); }
            let (yes, no) = counts(&fills);
            let code = match std::str::from_utf8(statement.listing.id().code()) { Ok(code) => code, Err(_) => continue };
            let posting_id = format!("settle:{code}");
            let mut posting = PostingInputs { occurrence_id: super::identity(&[&ledger.origin, &ledger.account,
                "closed-position-payment", &statement.record_id]), record_id: statement.record_id.clone(), posting_id,
                kind: "paired_collateral".to_owned(), listing: statement.listing.clone(),
                inputs: vec![("yes_count".to_owned(), yes.clone()), ("no_count".to_owned(), no.clone())],
                effective_at: Some(statement.updated_at.clone()), order_id: None };
            let Some((pair_occurrence, pair_term, _)) = super::compile_one(view, &ledger.origin, &posting) else { continue; };
            let paired = pair_term.expression.eval(&pair_occurrence);
            posting.kind = "closed_position_cash_report".to_owned();
            posting.inputs = vec![("total_traded".to_owned(), statement.total_traded.clone()),
                ("realized_pnl".to_owned(), statement.realized_pnl.clone()), ("paired_collateral".to_owned(), paired)];
            let Some((report, report_term, _)) = super::compile_one(view, &ledger.origin, &posting) else { continue; };
            let paid = report_term.expression.eval(&report);
            if equal(Coordinate::Position, &yes, &no) {
                if equal(Coordinate::Cash, &paid, &Q::zero()) {
                    events.extend(offsets(view, ledger, &statement.listing, &fills, &sources));
                }
                continue;
            }
            let Some(fix) = view.payout_fix(&statement.listing) else { continue; };
            if fix.preliminary || fix.disputed { continue; }
            let Some(listing) = view.listing(&statement.listing) else { continue; };
            let mut clocks = listing.params.iter().filter(|parameter| parameter.quantity.id().code() == b"settlement_time");
            let Some(parameter) = clocks.next() else { continue; };
            let ParamValue::Instant { value: paid_at } = &parameter.value else { continue; };
            if clocks.next().is_some() { continue; }
            let Some(full_payout) = view.listing_full_payout(&ledger.origin, code) else { continue; };
            if !equal(Coordinate::Cash, &full_payout, &Q::one()) { continue; }
            let outcome_sources = view.source_lineages().values().flat_map(|lineage| &lineage.revisions)
                .filter(|revision| revision.record == fix.record && revision.has_body()
                    && revision.version.source.id().registry() == b"venue-frame")
                .map(|revision| revision.version.clone()).collect::<Vec<_>>();
            if outcome_sources.is_empty() { continue; }
            append_sources(&mut sources, &outcome_sources);
            posting.kind = "settlement_cash".to_owned();
            posting.inputs = vec![("yes_count".to_owned(), yes), ("no_count".to_owned(), no),
                ("settlement_price".to_owned(), fix.value.clone())];
            let Some((outcome, outcome_term, _)) = super::compile_one(view, &ledger.origin, &posting) else { continue; };
            let expected_cash = outcome_term.expression.eval(&outcome);
            if equal(Coordinate::Cash, &expected_cash, &Q::zero()) {
                if !equal(Coordinate::Cash, &paid, &Q::zero()) { continue; }
                let Some(position_events) = position(view, ledger, &posting, &sources) else { continue; };
                events.extend(offsets(view, ledger, &statement.listing, &fills, &sources));
                events.extend(position_events);
                continue;
            }
            if ledger.postings.contains_key(&posting.posting_id)
                || paid_at.ticks_ns() != statement.updated_at.ticks_ns() { continue; }
            let Some(cash_events) = cash(view, ledger, posting.clone(), paid, &sources) else { continue; };
            let Some(position_events) = position(view, ledger, &posting, &sources) else { continue; };
            events.extend(offsets(view, ledger, &statement.listing, &fills, &sources));
            events.extend(cash_events);
            events.extend(position_events);
        }
    }
    events
}
