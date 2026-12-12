//! Compile held claims from the same native occurrences and governing laws as conservation.
//! A signed position is one coordinate of a claim. A prepaid complement also owns fixed cash;
//! acquisition cost, a keeper mark, and a balancing residual do not supply that entitlement.

use std::collections::BTreeMap;

use exact::conservation::{
    ClaimPosition, TermPosting, binary_execution_claim, check_posting_term, check_principal_claim,
    claim_after, conservation_admits,
};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset};
use exact::num::Q;
use exact::schema::SourceVersion;
use serde_json::{Value, json};
use view::state::{AccountPositions, PositionLedger};
use view::terms::{build_term_context, is_term_active_at, scope_specificity};
use view::{AccountLedger, PostingInputs, VenueTermRecord, VenueTermRule, View, scoped_key};

use super::{NameKey, checked, integer, name, qs, quote_asset, scalar_expression_json};

pub(super) struct Holding {
    pub origin: String,
    pub account: String,
    pub listing: Agreement,
    pub quantity: Q,
    pub asset: Option<Asset>,
    pub cut: Option<u64>,
    pub claim: Result<(ClaimPosition, Value), String>,
}

type PrincipalIndex<'a> =
    BTreeMap<(String, NameKey, u64), Vec<(&'a AccountLedger, &'a PostingInputs)>>;

fn source_identity(source: &SourceVersion) -> Value {
    json!({"source":name(source.source.id()),
        "sha256":String::from_utf8(source.digest.lower_hex()).expect("hex is UTF-8")})
}

fn declaration_identity(declaration: &VenueTermRecord) -> Value {
    json!({"id":declaration.id,"origin":declaration.origin,
        "effective_from":declaration.effective_from.as_ref().map(|at|integer(at.ticks_ns())),
        "effective_until":declaration.effective_until.as_ref().map(|at|integer(at.ticks_ns())),
        "citations":declaration.provenance.iter().map(|citation|json!({
            "document":citation.doc_key,"sha256":String::from_utf8(citation.sha256.lower_hex()).expect("hex is UTF-8"),
            "from":citation.from,"through":citation.through})).collect::<Vec<_>>()})
}

/// Select the effective contract law independently of fees and book availability. The existing
/// `yes_price` posting input denotes the money price of the binary unit payoff under this law.
/// A futures margin posting or an unnamed price input is not this fully paid claim operator.
fn contract_law<'a>(
    view: &'a View,
    origin: &str,
    listing: &Agreement,
    at: &UtcInstant,
) -> Result<&'a VenueTermRecord, String> {
    let declaration = view.listing(listing);
    let code = String::from_utf8_lossy(listing.id().code());
    let context = build_term_context(&code, declaration.as_ref(), &[]);
    let mut candidates = Vec::new();
    for ((term_origin, _), term) in view.venue_terms() {
        if term_origin != origin || !is_term_active_at(term, at) {
            continue;
        }
        if !matches!(term.rule, VenueTermRule::ContractSpec(_)) {
            continue;
        }
        if let Some(score) = scope_specificity(&term.scope, None, &context) {
            candidates.push((score, term));
        }
    }
    let max = candidates
        .iter()
        .map(|(score, _)| *score)
        .max()
        .ok_or("effective binary contract law is missing")?;
    candidates.retain(|(score, _)| *score == max);
    if candidates.len() != 1 {
        return Err("effective binary contract law is ambiguous".to_owned());
    }
    let term = candidates[0].1;
    let VenueTermRule::ContractSpec(spec) = &term.rule else {
        unreachable!()
    };
    if !spec.is_binary
        || spec.short_unbounded
        || spec
            .full_payout
            .as_ref()
            .is_none_or(|p| p.is_zero() || p.is_negative())
        || view.retained_governing_source(term).is_none()
    {
        return Err(
            "retained binary unit-payoff and fully paid principal correspondence is missing"
                .to_owned(),
        );
    }
    Ok(term)
}

fn compile_claim(
    view: &View,
    origin: &str,
    ledger: &AccountPositions,
    held: &PositionLedger,
    principals: &PrincipalIndex<'_>,
    quantity: &Q,
) -> Result<(ClaimPosition, Value), String> {
    let key = scoped_key(held.listing.id());
    let mut result = ClaimPosition {
        quantity: Q::zero(),
        cash_entitlement: Q::zero(),
    };
    let mut applications = Vec::new();
    for (posting_id, delta) in &held.postings {
        let input = ledger
            .posting_inputs
            .get(posting_id)
            .ok_or_else(|| format!("native inputs missing for position posting {posting_id}"))?;
        if input.listing != held.listing || input.record_id.is_empty() {
            return Err(format!(
                "position occurrence identity disagrees for {posting_id}"
            ));
        }
        let effective = input
            .effective_at
            .as_ref()
            .ok_or_else(|| format!("native effective time missing for {posting_id}"))?;
        let evidence = ledger
            .posting_terms
            .get(&(key.clone(), posting_id.clone()))
            .ok_or_else(|| format!("governing position application missing for {posting_id}"))?;
        let occurrence = ledger
            .occurrences
            .get(&evidence.occurrence_id)
            .ok_or_else(|| format!("position occurrence missing for {posting_id}"))?;
        let (term, source) = ledger
            .published_posting_terms
            .get(&evidence.term_id)
            .ok_or_else(|| format!("position posting law missing for {posting_id}"))?;
        let originals: Vec<_> = ledger
            .occurrence_sources
            .get(&evidence.occurrence_id)
            .into_iter()
            .flatten()
            .filter(|record| {
                record.record_id == input.record_id && view.has_retained_source(&record.source)
            })
            .collect();
        if originals.is_empty()
            || !view.posting_declaration_matches(origin, input, occurrence, term, source)
        {
            return Err(format!(
                "retained position source correspondence missing for {posting_id}"
            ));
        }
        checked(check_posting_term(
            &TermPosting {
                occurrence_id: evidence.occurrence_id,
                term_id: evidence.term_id,
                amount: delta.clone(),
            },
            occurrence,
            term,
        ))?;
        match input.kind.as_str() {
            "execution_position" => {
                let principal_key = (input.record_id.clone(), key.clone(), input.occurrence_id);
                let matches = principals
                    .get(&principal_key)
                    .ok_or_else(|| format!("native principal missing for {}", input.record_id))?;
                let [(cash, principal)] = matches.as_slice() else {
                    return Err(format!(
                        "native principal currency or identity is ambiguous for {}",
                        input.record_id
                    ));
                };
                let listing = view
                    .listing(&held.listing)
                    .ok_or("native listing and settlement currency are missing")?;
                if quote_asset(&listing).as_ref() != Some(&cash.asset)
                    || principal.inputs != input.inputs
                    || principal.effective_at != input.effective_at
                    || principal.order_id != input.order_id
                {
                    return Err(format!(
                        "principal and position source coordinates disagree for {}",
                        input.record_id
                    ));
                }
                let cash_evidence = cash
                    .posting_terms
                    .get(&principal.posting_id)
                    .ok_or("governing principal application is missing")?;
                let cash_occurrence = cash
                    .occurrences
                    .get(&cash_evidence.occurrence_id)
                    .ok_or("principal occurrence is missing")?;
                let (cash_term, cash_source) = cash
                    .published_posting_terms
                    .get(&cash_evidence.term_id)
                    .ok_or("governing principal law is missing")?;
                let cash_originals: Vec<_> = cash
                    .occurrence_sources
                    .get(&cash_evidence.occurrence_id)
                    .into_iter()
                    .flatten()
                    .filter(|record| {
                        record.record_id == principal.record_id
                            && view.has_retained_source(&record.source)
                    })
                    .collect();
                if cash_originals.is_empty()
                    || !view.posting_declaration_matches(
                        origin,
                        principal,
                        cash_occurrence,
                        cash_term,
                        cash_source,
                    )
                {
                    return Err("retained principal source correspondence is missing".to_owned());
                }
                let declaration = view
                    .posting_formula(origin, principal)
                    .ok_or("effective principal formula is missing")?;
                let VenueTermRule::PostingFormula(formula) = &declaration.rule else {
                    unreachable!()
                };
                let price_input = formula
                    .inputs
                    .iter()
                    .position(|field| field == "yes_price")
                    .ok_or("principal law does not declare a binary unit-payoff quote input")?;
                let contract = contract_law(view, origin, &held.listing, effective)?;
                // The original decoder's canonical intent roles define acquired/disposed
                // YES/NO rights independently of cash. Principal is checked against that
                // claim; a fixed charge can never become an asset through an intercept.
                let native_input = |name: &str| -> Result<&Q, String> {
                    let mut matching = input.inputs.iter().filter(|(field, _)| field == name);
                    let value = matching
                        .next()
                        .ok_or_else(|| format!("native claim intent does not bind {name}"))?;
                    if matching.next().is_some() {
                        return Err(format!("native claim intent ambiguously binds {name}"));
                    }
                    Ok(&value.1)
                };
                let VenueTermRule::ContractSpec(spec) = &contract.rule else {
                    unreachable!()
                };
                let expected = checked(binary_execution_claim(
                    native_input("quantity")?,
                    native_input("cash_direction")?,
                    native_input("position_direction")?,
                    native_input("no_contract")?,
                    spec.full_payout
                        .as_ref()
                        .ok_or("declared binary payout is missing")?,
                ))?;
                if expected.quantity != *delta {
                    return Err(
                        "native YES/NO claim intent disagrees with the verified position posting"
                            .to_owned(),
                    );
                }
                // This source correspondence supplements the independent intent check. A
                // matching document digest on its own does not establish a claim's value.
                if !contract.provenance.iter().any(|contract_source| {
                    declaration.provenance.iter().any(|principal_source| {
                        contract_source.doc_key == principal_source.doc_key
                            && contract_source.sha256 == principal_source.sha256
                    })
                }) {
                    return Err(
                        "principal law lacks its governing binary payoff correspondence".to_owned(),
                    );
                }
                let amount = &cash
                    .postings
                    .get(&principal.posting_id)
                    .ok_or("keeper principal posting is missing")?
                    .amount;
                let change = checked(check_principal_claim(
                    &TermPosting {
                        occurrence_id: cash_evidence.occurrence_id,
                        term_id: cash_evidence.term_id,
                        amount: amount.clone(),
                    },
                    cash_occurrence,
                    cash_term,
                    price_input,
                    &expected,
                ))?;
                result = claim_after(&result, &change);
                applications.push(json!({"record_id":input.record_id,"occurrence_id":input.occurrence_id,
                    "position_posting_id":posting_id,"principal_posting_id":principal.posting_id,
                    "asset":name(cash.asset.id()),"effective_at":integer(effective.ticks_ns()),
                    "position_term_id":term.id,"principal_term_id":cash_term.id,
                    "principal_law":declaration_identity(declaration),"contract_law":declaration_identity(contract),
                    "principal_expression":scalar_expression_json(&cash_term.expression),
                    "quote_input":price_input,"inputs":principal.inputs.iter().map(|(field,value)|json!([field,qs(value)])).collect::<Vec<_>>(),
                    "principal":qs(amount),"quantity":qs(&change.quantity),"cash_entitlement":qs(&change.cash_entitlement),
                    "position_sources":originals.iter().map(|record|source_identity(&record.source)).collect::<Vec<_>>(),
                    "principal_sources":cash_originals.iter().map(|record|source_identity(&record.source)).collect::<Vec<_>>() }));
            }
            "settlement_position" => {
                // A quantity closure alone neither pays nor cancels the claim. Even an
                // ordinary YES position can turn into an unpaid settlement receivable.
                // The native position application supplies no discharge/payoff or cash
                // application correspondence, so it cannot establish the resulting claim.
                return Err(
                    "settlement requires source-bound claim discharge, cash entitlement and cash applications"
                        .to_owned(),
                );
            }
            kind => {
                return Err(format!(
                    "source-defined claim change is missing for position kind {kind}"
                ));
            }
        }
    }
    if result.quantity != *quantity {
        return Err("compiled claim does not match the current inventory quantity".to_owned());
    }
    Ok((
        result,
        json!({"inventory_cut":ledger.inventory_cut,
        "covered_inventory_cut":ledger.covered_inventory_cut,"applications":applications,
        "coverage_sources":ledger.coverage_sources.iter().map(source_identity).collect::<Vec<_>>() }),
    ))
}

/// Inventory absence means zero only under the checked whole-account inventory. Historical
/// attestation rows and zero net quantities remain visible until their claim history is closed.
pub(super) fn compile(view: &View) -> Vec<Holding> {
    let mut holdings = Vec::new();
    for ((origin, account), ledger) in view.all_account_positions() {
        let conservation = conservation_admits(&view.check_account_positions(origin, account));
        let mut principals: PrincipalIndex<'_> = BTreeMap::new();
        for cash in view
            .accounts()
            .values()
            .filter(|cash| cash.origin == *origin && cash.account == *account)
        {
            for input in cash
                .posting_inputs
                .values()
                .filter(|input| input.kind == "execution_principal")
            {
                principals
                    .entry((
                        input.record_id.clone(),
                        scoped_key(input.listing.id()),
                        input.occurrence_id,
                    ))
                    .or_default()
                    .push((cash, input));
            }
        }
        for (key, held) in &ledger.positions {
            let attested = held.attestation.as_ref();
            let quantity = if conservation
                && ledger
                    .inventory
                    .as_ref()
                    .is_some_and(|inventory| !inventory.contains_key(key))
            {
                Q::zero()
            } else {
                match attested {
                    Some(record) => record.qty.clone(),
                    // This remains conditional without the whole inventory. Retain the
                    // recorded changes instead of inventing a zero holding for that gap.
                    None => exact::conservation::sum_postings(
                        &held.postings.values().cloned().collect::<Vec<_>>(),
                    ),
                }
            };
            let asset = attested
                .and_then(|record| record.asset.clone())
                .or_else(|| view.listing(&held.listing).as_ref().and_then(quote_asset));
            let claim = if conservation {
                compile_claim(view, origin, ledger, held, &principals, &quantity)
            } else {
                Err("whole-account position inventory and native posting conservation are unestablished".to_owned())
            };
            holdings.push(Holding {
                origin: origin.clone(),
                account: account.clone(),
                listing: held.listing.clone(),
                quantity,
                asset,
                cut: ledger.inventory_cut,
                claim,
            });
        }
    }
    holdings
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::fs;
    use std::path::Path;

    use exact::conservation::claim_value;
    use exact::name::{Scoped, Source};
    use intake::Fold;
    use tape::record::{Direction, Envelope, Record, Seq};
    use view::{Event, RetainedSourceDocument, Stamp};

    use super::*;

    fn original_execution_page() -> Fold {
        let raw = include_bytes!("../../../rows/sources/polymarket-us.json");
        let mut fold = Fold::new();
        fold.load_venue_terms_bytes(raw)
            .expect("source declarations");
        let stamp = Stamp {
            wall_ns: 1_796_452_800_000_000_000,
            monotonic_ns: 1,
        };
        let mut retained = BTreeSet::new();
        for event in intake::terms::decode_venue_terms(raw).expect("source declarations") {
            let Event::VenueTermDeclared(term) = event else {
                unreachable!()
            };
            if !matches!(
                term.rule,
                VenueTermRule::PostingFormula(_) | VenueTermRule::ContractSpec(_)
            ) {
                continue;
            }
            for citation in term.provenance {
                if !retained.insert((citation.doc_key.clone(), citation.sha256.bytes().to_vec())) {
                    continue;
                }
                let body = fs::read(
                    Path::new(env!("CARGO_MANIFEST_DIR"))
                        .join("../../rows/evidence")
                        .join(&citation.file),
                )
                .expect("retained governing bytes");
                let document = RetainedSourceDocument::from_bytes(
                    Source::of(Scoped::of(
                        b"governing-document",
                        citation.doc_key.as_bytes(),
                    )),
                    body,
                );
                assert!(document.version().digest == citation.sha256);
                fold.view_mut().apply(0, stamp, &document.into_event());
            }
        }
        let payload = evidence::list("20261205T073848Z/pmus")
            .into_iter()
            .filter(|path| {
                let mut parts = evidence::file_name(path).split('_');
                parts.next() == Some("portfolio") && parts.next() == Some("activities")
            })
            .map(|path| evidence::read(&path))
            .find(|bytes| {
                serde_json::from_slice::<Value>(bytes).expect("original activity page")
                    ["activities"]
                    .as_array()
                    .expect("activities")
                    .iter()
                    .any(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
            })
            .expect("retained native executions");
        let taken = fold.take(&Envelope {
            seq: Seq(1),
            stamp: tape::clock::Stamp {
                wall_ns: stamp.wall_ns,
                monotonic_ns: stamp.monotonic_ns,
            },
            record: Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: "rest/activities".to_owned(),
                account: "claim-source-control".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload,
            },
        });
        assert!(taken.decode_error.is_none(), "{:?}", taken.decode_error);
        fold
    }

    #[test]
    fn original_yes_no_intents_bind_claims_before_account_netting() {
        let fold = original_execution_page();
        let view = fold.view();
        let mut directions = BTreeSet::new();
        let mut count = 0;
        for ((origin, account), ledger) in view.all_account_positions() {
            let mut principals: PrincipalIndex<'_> = BTreeMap::new();
            for cash in view
                .accounts()
                .values()
                .filter(|cash| cash.origin == *origin && cash.account == *account)
            {
                for input in cash
                    .posting_inputs
                    .values()
                    .filter(|input| input.kind == "execution_principal")
                {
                    principals
                        .entry((
                            input.record_id.clone(),
                            scoped_key(input.listing.id()),
                            input.occurrence_id,
                        ))
                        .or_default()
                        .push((cash, input));
                }
            }
            for input in ledger
                .posting_inputs
                .values()
                .filter(|input| input.kind == "execution_position")
            {
                let delta =
                    &ledger.positions[&scoped_key(input.listing.id())].postings[&input.posting_id];
                // This controls the native claim operator on one intact recorded execution.
                // It does not assert account inception or manufacture a whole-account receipt.
                let held = PositionLedger {
                    listing: input.listing.clone(),
                    postings: BTreeMap::from([(input.posting_id.clone(), delta.clone())]),
                    attestation: None,
                };
                let (claim, evidence) =
                    match compile_claim(view, origin, ledger, &held, &principals, delta) {
                        Ok(value) => value,
                        Err(reason) => panic!("original execution {}: {reason}", input.record_id),
                    };
                let field = |name: &str| {
                    &input
                        .inputs
                        .iter()
                        .find(|(field, _)| field == name)
                        .expect("original native intent role")
                        .1
                };
                let quantity = field("quantity");
                let buy = field("cash_direction").is_negative();
                let no = !field("no_contract").is_zero();
                directions.insert((buy, no));
                let signed = if buy {
                    quantity.clone()
                } else {
                    quantity.neg()
                };
                let (at_zero, at_one) = if no {
                    (signed, Q::zero())
                } else {
                    (Q::zero(), signed)
                };
                assert!(claim_value(&claim, &Q::zero()) == at_zero);
                assert!(claim_value(&claim, &Q::one()) == at_one);
                assert_eq!(
                    evidence["applications"]
                        .as_array()
                        .expect("source receipt")
                        .len(),
                    1
                );

                let mut altered = held;
                altered
                    .postings
                    .insert(input.posting_id.clone(), delta.add(&Q::one()));
                assert!(
                    compile_claim(
                        view,
                        origin,
                        ledger,
                        &altered,
                        &principals,
                        &delta.add(&Q::one())
                    )
                    .is_err(),
                    "an unchanged native occurrence cannot authorize a different claim quantity"
                );
                count += 1;
            }
        }
        assert!(count > 0);
        assert_eq!(
            directions,
            BTreeSet::from([(true, false), (true, true), (false, false), (false, true)])
        );
        // A real first page is deliberately incomplete. Correct execution arithmetic cannot
        // promote it to a source-bound current account inventory.
        assert!(compile(view).iter().all(|holding| holding.claim.is_err()));
    }

    #[test]
    fn original_positive_quantity_closure_does_not_establish_settlement_cash() {
        let fold = original_execution_page();
        let view = fold.view();
        let mut checked = 0;
        for ((origin, _), ledger) in view.all_account_positions() {
            for input in ledger.posting_inputs.values().filter(|input| {
                input.kind == "settlement_position"
                    && input
                        .inputs
                        .iter()
                        .any(|(field, value)| field == "before_quantity" && value.is_positive())
            }) {
                let delta =
                    &ledger.positions[&scoped_key(input.listing.id())].postings[&input.posting_id];
                let held = PositionLedger {
                    listing: input.listing.clone(),
                    postings: BTreeMap::from([(input.posting_id.clone(), delta.clone())]),
                    attestation: None,
                };
                // The original position application and governing quantity law are intact.
                // Presented alone, they cannot establish payment or cancellation of the
                // settlement entitlement, even when no NO-contract offset is involved.
                let result = compile_claim(view, origin, ledger, &held, &BTreeMap::new(), delta);
                assert!(matches!(result, Err(ref reason) if reason ==
                    "settlement requires source-bound claim discharge, cash entitlement and cash applications"));
                checked += 1;
            }
        }
        assert!(checked > 0, "retained positive-quantity settlement control");
    }
}
