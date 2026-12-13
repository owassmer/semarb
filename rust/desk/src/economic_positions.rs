//! Compile held claims from the same native occurrences and governing laws as conservation.
//! A signed position is one coordinate of a claim. A prepaid complement also owns fixed cash;
//! acquisition cost, a keeper mark, and a balancing residual do not supply that entitlement.

use std::collections::BTreeMap;

use exact::conservation::{
    binary_execution_claim, check_posting_term, check_principal_claim, claim_after, claim_value,
    conservation_admits, funded_binary_claim, unsettled_cash, ClaimPosition, TermPosting,
};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset};
use exact::num::{Cmp, Q};
use exact::schema::{Side, SourceVersion};
use serde_json::{json, Value};
use view::source::OccurrenceSource;
use view::state::{AccountPositions, PositionLedger, SettlementClaimRecord};
use view::terms::{build_term_context, is_term_active_at, scope_specificity};
use view::{scoped_key, AccountLedger, PostingInputs, VenueTermRecord, VenueTermRule, View};

use super::{checked, integer, name, qs, quote_asset, scalar_expression_json, NameKey};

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
type SettlementIndex<'a> =
    BTreeMap<(String, NameKey), Vec<(&'a AccountLedger, &'a SettlementClaimRecord)>>;

struct ClaimSources<'a> {
    principals: PrincipalIndex<'a>,
    settlements: SettlementIndex<'a>,
}

impl<'a> ClaimSources<'a> {
    fn new(ledgers: impl IntoIterator<Item = &'a AccountLedger>) -> Self {
        let mut principals: PrincipalIndex<'a> = BTreeMap::new();
        let mut settlements: SettlementIndex<'a> = BTreeMap::new();
        for cash in ledgers {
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
            for claim in cash.settlement_claims.values() {
                settlements
                    .entry((claim.record_id.clone(), scoped_key(claim.listing.id())))
                    .or_default()
                    .push((cash, claim));
            }
        }
        Self {
            principals,
            settlements,
        }
    }
}

fn native_input<'a>(posting: &'a PostingInputs, name: &str) -> Result<&'a Q, String> {
    let mut matching = posting.inputs.iter().filter(|(field, _)| field == name);
    let value = matching
        .next()
        .ok_or_else(|| format!("native claim input does not bind {name}"))?;
    if matching.next().is_some() {
        return Err(format!("native claim input ambiguously binds {name}"));
    }
    Ok(&value.1)
}

/// Reuse the exact four-way rights operator for the producer's signed YES/NO
/// decomposition. A disposal negates the right; a negative YES holding is not a prepaid NO.
fn signed_binary_claim(
    quantity: &Q,
    complement: bool,
    full_payout: &Q,
) -> Result<ClaimPosition, String> {
    let cash_direction = if quantity.is_negative() {
        Q::one()
    } else {
        Q::one().neg()
    };
    let position_direction = if complement {
        cash_direction.clone()
    } else {
        cash_direction.neg()
    };
    checked(binary_execution_claim(
        &quantity.abs(),
        &cash_direction,
        &position_direction,
        &if complement { Q::one() } else { Q::zero() },
        full_payout,
    ))
}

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
    {
        return Err(
            "retained binary unit-payoff and fully paid principal correspondence is missing"
                .to_owned(),
        );
    }
    super::policy::current_contract(view,term)?;
    Ok(term)
}

/// Bind the position resolution to its cash application before discharging either claim
/// coordinate. The producer's decomposition is checked against the independently compiled
/// execution prefix, not accepted merely because its derived cash balances the account.
fn compile_settlement(
    view: &View,
    origin: &str,
    input: &PostingInputs,
    held: &ClaimPosition,
    settlements: &SettlementIndex<'_>,
    position_sources: &[&OccurrenceSource],
) -> Result<(ClaimPosition, Value), String> {
    let matches = settlements
        .get(&(input.record_id.clone(), scoped_key(input.listing.id())))
        .ok_or("settlement requires source-bound claim discharge and cash application")?;
    let [(cash, claim)] = matches.as_slice() else {
        return Err("settlement currency or native resolution identity is ambiguous".to_owned());
    };
    let effective = input
        .effective_at
        .as_ref()
        .ok_or("settlement effective time is missing")?;
    let listing = view
        .listing(&input.listing)
        .ok_or("settlement listing and currency are missing")?;
    if cash.origin != origin
        || !cash.conflicts.is_empty()
        || quote_asset(&listing).as_ref() != Some(&cash.asset)
        || claim.effective_at != input.effective_at
        || input.order_id.is_some()
        || native_input(input, "before_quantity")? != &claim.before_quantity
        || native_input(input, "after_quantity")? != &claim.after_quantity
    {
        return Err("position resolution and cash application coordinates disagree".to_owned());
    }
    if held.quantity != claim.before_quantity || !claim.after_quantity.is_zero() {
        return Err("settlement does not discharge the compiled native claim prefix".to_owned());
    }
    let contract = contract_law(view, origin, &input.listing, effective)?;
    let VenueTermRule::ContractSpec(spec) = &contract.rule else {
        unreachable!()
    };
    let full_payout = spec
        .full_payout
        .as_ref()
        .ok_or("settlement contract payout is missing")?;
    let complement = checked(funded_binary_claim(Side::Sell, &Q::one(), full_payout))?;
    if claim.yes_payout.is_negative()
        || claim.no_payout.is_negative()
        || claim_value(&complement, &claim.yes_payout) != claim.no_payout
    {
        return Err(
            "settlement payouts disagree with the declared complementary rights".to_owned(),
        );
    }
    let yes = claim
        .bound_yes_claim
        .as_ref()
        .ok_or("settlement YES discharge is not bound")?;
    let no = claim
        .bound_no_claim
        .as_ref()
        .ok_or("settlement NO discharge is not bound")?;
    let discharged = claim_after(
        &signed_binary_claim(yes, false, full_payout)?,
        &signed_binary_claim(no, true, full_payout)?,
    );
    if discharged != *held {
        return Err(
            "settlement decomposition disagrees with the compiled YES/NO rights".to_owned(),
        );
    }

    let posting = cash
        .postings
        .get(&claim.posting_id)
        .ok_or("settlement cash posting is missing")?;
    let payment = cash
        .posting_inputs
        .get(&claim.posting_id)
        .ok_or("settlement cash law inputs are missing")?;
    if payment.kind != "settlement_cash"
        || payment.posting_id != claim.posting_id
        || payment.occurrence_id != claim.occurrence_id
        || payment.record_id != input.record_id
        || payment.listing != input.listing
        || payment.effective_at != input.effective_at
        || payment.order_id.is_some()
        || posting.posting_id != claim.posting_id
        || posting.effective_at != input.effective_at
        || claim.applied_cash.as_ref() != Some(&posting.amount)
        || native_input(payment, "yes_claim")? != yes
        || native_input(payment, "no_claim")? != no
        || native_input(payment, "yes_payout")? != &claim.yes_payout
        || native_input(payment, "no_payout")? != &claim.no_payout
    {
        return Err(
            "settlement cash inputs do not name this resolution and discharged claim".to_owned(),
        );
    }
    let evidence = cash
        .posting_terms
        .get(&claim.posting_id)
        .ok_or("governing settlement cash application is missing")?;
    let occurrence = cash
        .occurrences
        .get(&evidence.occurrence_id)
        .ok_or("settlement cash occurrence is missing")?;
    let (term, source) = cash
        .published_posting_terms
        .get(&evidence.term_id)
        .ok_or("governing settlement cash law is missing")?;
    let originals: Vec<_> = cash
        .occurrence_sources
        .get(&evidence.occurrence_id)
        .into_iter()
        .flatten()
        .filter(|record| {
            record.record_id == input.record_id && view.has_retained_source(&record.source)
        })
        .collect();
    if evidence.occurrence_id != claim.occurrence_id
        || evidence.order_id.is_some()
        || !originals.iter().any(|cash_record| {
            position_sources
                .iter()
                .any(|position_record| cash_record.source == position_record.source)
        })
        || !view.posting_declaration_matches(origin, payment, occurrence, term, source)
    {
        return Err(
            "retained settlement position and cash source correspondence is missing".to_owned(),
        );
    }
    let paid = checked(check_posting_term(
        &TermPosting {
            occurrence_id: evidence.occurrence_id,
            term_id: evidence.term_id,
            amount: posting.amount.clone(),
        },
        occurrence,
        term,
    ))?;
    let entitlement = claim_value(held, &claim.yes_payout);
    if paid != entitlement {
        return Err(
            "settlement cash law does not apply the discharged claim's entitlement".to_owned(),
        );
    }
    let next = ClaimPosition {
        quantity: claim.after_quantity.clone(),
        cash_entitlement: unsettled_cash(&entitlement, std::slice::from_ref(&paid)),
    };
    let declaration = view
        .posting_formula(origin, payment)
        .ok_or("effective settlement cash formula is missing")?;
    Ok((
        next.clone(),
        json!({"record_id":input.record_id,"position_occurrence_id":input.occurrence_id,
            "cash_occurrence_id":claim.occurrence_id,"position_posting_id":input.posting_id,
            "cash_posting_id":claim.posting_id,"asset":name(cash.asset.id()),
            "effective_at":integer(effective.ticks_ns()),"cash_term_id":term.id,
            "contract_law":declaration_identity(contract),"cash_law":declaration_identity(declaration),
            "cash_expression":scalar_expression_json(&term.expression),
            "inputs":payment.inputs.iter().map(|(field,value)|json!([field,qs(value)])).collect::<Vec<_>>(),
            "discharged_quantity":qs(&held.quantity),"discharged_cash_entitlement":qs(&held.cash_entitlement),
            "settlement_entitlement":qs(&entitlement),"applied_cash":qs(&paid),
            "quantity":qs(&next.quantity),"cash_entitlement":qs(&next.cash_entitlement),
            "position_sources":position_sources.iter().map(|record|source_identity(&record.source)).collect::<Vec<_>>(),
            "cash_sources":originals.iter().map(|record|source_identity(&record.source)).collect::<Vec<_>>() }),
    ))
}

fn compile_claim(
    view: &View,
    origin: &str,
    ledger: &AccountPositions,
    held: &PositionLedger,
    sources: &ClaimSources<'_>,
    quantity: &Q,
) -> Result<(ClaimPosition, Value), String> {
    let key = scoped_key(held.listing.id());
    let mut result = ClaimPosition {
        quantity: Q::zero(),
        cash_entitlement: Q::zero(),
    };
    let mut postings = Vec::new();
    for (posting_id, delta) in &held.postings {
        let input = ledger
            .posting_inputs
            .get(posting_id)
            .ok_or_else(|| format!("native inputs missing for position posting {posting_id}"))?;
        if input.listing != held.listing
            || input.posting_id != *posting_id
            || input.record_id.is_empty()
        {
            return Err(format!(
                "position occurrence identity disagrees for {posting_id}"
            ));
        }
        let effective = input
            .effective_at
            .as_ref()
            .ok_or_else(|| format!("native effective time missing for {posting_id}"))?;
        postings.push((posting_id, delta, input, effective));
    }
    // REST activity pages arrive newest first. Settlement consumes the native effective-time
    // prefix, never the map's posting-ID order or the order in which pages were received.
    postings.sort_by(
        |left, right| match left.3.ticks_ns().compare(right.3.ticks_ns()) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => left.0.cmp(right.0),
            Cmp::Greater => std::cmp::Ordering::Greater,
        },
    );
    let mut applications = Vec::new();
    let mut previous: Option<(&UtcInstant, bool)> = None;
    for (posting_id, delta, input, effective) in postings {
        let settlement = input.kind == "settlement_position";
        if previous.is_some_and(|(at, was_settlement)| {
            at.clock() != effective.clock()
                || ((settlement || was_settlement) && !at.strictly_before(effective))
        }) {
            return Err("native execution and settlement chronology is not established".to_owned());
        }
        previous = Some((effective, settlement));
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
                let matches = sources
                    .principals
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
                let VenueTermRule::ContractSpec(spec) = &contract.rule else {
                    unreachable!()
                };
                let expected = checked(binary_execution_claim(
                    native_input(input, "quantity")?,
                    native_input(input, "cash_direction")?,
                    native_input(input, "position_direction")?,
                    native_input(input, "no_contract")?,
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
                let (next, mut application) = compile_settlement(
                    view,
                    origin,
                    input,
                    &result,
                    &sources.settlements,
                    &originals,
                )?;
                application["position_term_id"] = json!(term.id);
                applications.push(application);
                result = next;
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
pub(super) fn compile(view: &View, pools: &[super::NativePool]) -> Vec<Holding> {
    let accounts = pools.iter().map(|p| (p.origin.as_str(), p.account.as_str())).collect::<std::collections::BTreeSet<_>>();
    compile_accounts(view, |origin, account| accounts.contains(&(origin, account)))
}

pub(super) fn compile_accounts(
    view: &View,
    included: impl Fn(&str, &str) -> bool,
) -> Vec<Holding> {
    let mut holdings = Vec::new();
    for ((origin, account), ledger) in view.all_account_positions() {
        if !included(origin, account) {
            continue;
        }
        let conservation = conservation_admits(&view.check_account_positions(origin, account));
        let sources = ClaimSources::new(
            view.accounts()
                .values()
                .filter(|cash| cash.origin == *origin && cash.account == *account),
        );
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
                compile_claim(view, origin, ledger, held, &sources, &quantity)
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

    use exact::name::{Scoped, Source};
    use intake::Fold;
    use tape::record::{Direction, Envelope, Record, Seq};
    use view::{Event, RetainedSourceDocument, Stamp};

    use super::*;

    fn source_fold() -> Fold {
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
        fold
    }

    fn original_activity_paths() -> Vec<String> {
        evidence::list("20261205T073848Z/pmus")
            .into_iter()
            .filter(|path| {
                let mut parts = evidence::file_name(path).split('_');
                parts.next() == Some("portfolio") && parts.next() == Some("activities")
            })
            .collect()
    }

    fn take_activity_page(fold: &mut Fold, cut: u64, payload: Vec<u8>) {
        let taken = fold.take(&Envelope {
            seq: Seq(cut),
            stamp: tape::clock::Stamp {
                wall_ns: 1_796_452_800_000_000_000,
                monotonic_ns: cut,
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
    }

    fn original_execution_page() -> Fold {
        let mut fold = source_fold();
        let payload = original_activity_paths()
            .into_iter()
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
        take_activity_page(&mut fold, 1, payload);
        fold
    }

    fn original_settlement_history() -> Fold {
        let mut fold = source_fold();
        let paths = original_activity_paths();
        assert_eq!(paths.len(), 71, "complete pinned activity traversal");
        for (index, path) in paths.iter().enumerate() {
            take_activity_page(
                &mut fold,
                u64::try_from(index).expect("page index") + 1,
                evidence::read(path),
            );
        }
        fold
    }

    #[test]
    fn original_yes_no_intents_bind_claims_before_account_netting() {
        let fold = original_execution_page();
        let view = fold.view();
        let mut directions = BTreeSet::new();
        let mut count = 0;
        for ((origin, account), ledger) in view.all_account_positions() {
            let sources = ClaimSources::new(
                view.accounts()
                    .values()
                    .filter(|cash| cash.origin == *origin && cash.account == *account),
            );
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
                    match compile_claim(view, origin, ledger, &held, &sources, delta) {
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
                        &sources,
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
        let claims = compile_accounts(view, |_, _| true);
        assert!(!claims.is_empty() && claims.iter().all(|holding| holding.claim.is_err()));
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
                let result = compile_claim(
                    view,
                    origin,
                    ledger,
                    &held,
                    &ClaimSources::new(std::iter::empty()),
                    delta,
                );
                assert!(
                    result.is_err(),
                    "position closure alone cannot discharge a cash entitlement"
                );
                checked += 1;
            }
        }
        assert!(checked > 0, "retained positive-quantity settlement control");
    }

    #[test]
    fn original_settlements_discharge_claims_against_their_checked_cash_applications() {
        let fold = original_settlement_history();
        let view = fold.view();
        let mut count = 0;
        let mut positive = 0;
        let mut negative = 0;
        let mut zero = 0;
        let mut payments = Vec::new();
        for ((origin, account), ledger) in view.all_account_positions() {
            let sources = ClaimSources::new(
                view.accounts()
                    .values()
                    .filter(|cash| cash.origin == *origin && cash.account == *account),
            );
            for input in ledger
                .posting_inputs
                .values()
                .filter(|input| input.kind == "settlement_position")
            {
                let held = &ledger.positions[&scoped_key(input.listing.id())];
                let (closed, receipt) =
                    match compile_claim(view, origin, ledger, held, &sources, &Q::zero()) {
                        Ok(result) => result,
                        Err(reason) => panic!("retained settlement: {reason}"),
                    };
                assert!(closed.quantity.is_zero());
                assert!(closed.cash_entitlement.is_zero());
                let [(cash, resolution)] = sources.settlements
                    [&(input.record_id.clone(), scoped_key(input.listing.id()))]
                    .as_slice()
                else {
                    panic!("one native resolution");
                };
                let paid = &cash.postings[&resolution.posting_id].amount;
                positive += usize::from(paid.is_positive());
                negative += usize::from(paid.is_negative());
                zero += usize::from(paid.is_zero());
                payments.push(paid.clone());
                let applications = receipt["applications"].as_array().expect("applications");
                let settlement = applications.last().expect("settlement after executions");
                assert_eq!(settlement["cash_posting_id"], resolution.posting_id);
                assert_eq!(settlement["applied_cash"], qs(paid));
                assert_eq!(settlement["cash_entitlement"], "0");
                assert!(applications.len() > 1, "actual acquisition prefix retained");
                count += 1;
            }
        }
        assert_eq!((count, positive, negative, zero), (154, 18, 49, 87));
        assert!(
            exact::conservation::sum_postings(&payments)
                == Q::from_u64_ratio(
                    exact::num::Sign::Neg,
                    47_329,
                    exact::num::PosMag::from_u64(100).expect("positive denominator"),
                )
        );
        // An activity traversal is still not a whole-account inventory completion. These
        // positive claim applications do not manufacture that independent admission evidence.
        let claims = compile_accounts(view, |_, _| true);
        assert!(!claims.is_empty() && claims.iter().all(|holding| holding.claim.is_err()));
    }

    #[test]
    fn retained_settlement_rejects_payment_identity_law_rights_and_chronology_mutations() {
        let fold = original_settlement_history();
        let view = fold.view();
        let ((origin, account), ledger) = view
            .all_account_positions()
            .iter()
            .find(|((origin, _), _)| origin == "polymarket-us")
            .expect("native PMUS positions");
        let cash = view
            .accounts()
            .values()
            .find(|cash| cash.origin == *origin && cash.account == *account)
            .expect("native cash ledger");
        let resolution = cash
            .settlement_claims
            .values()
            .find(|claim| claim.applied_cash.as_ref().is_some_and(Q::is_positive))
            .expect("a retained cash-paying settlement");
        let listing_key = scoped_key(resolution.listing.id());
        let compile_with = |cash: &AccountLedger, positions: &AccountPositions| {
            compile_claim(
                view,
                origin,
                positions,
                &positions.positions[&listing_key],
                &ClaimSources::new(std::iter::once(cash)),
                &Q::zero(),
            )
        };
        assert!(compile_with(cash, ledger).is_ok());
        let cause = &cash.posting_terms[&resolution.posting_id];

        let mut missing_law = cash.clone();
        missing_law.published_posting_terms.remove(&cause.term_id);
        assert!(compile_with(&missing_law, ledger).is_err());

        let mut missing_source = cash.clone();
        missing_source
            .occurrence_sources
            .remove(&cause.occurrence_id);
        assert!(compile_with(&missing_source, ledger).is_err());

        let mut wrong_identity = cash.clone();
        wrong_identity
            .settlement_claims
            .get_mut(&resolution.posting_id)
            .expect("resolution")
            .record_id
            .push_str("-different-resolution");
        assert!(compile_with(&wrong_identity, ledger).is_err());

        let mut wrong_payment = cash.clone();
        let amount = wrong_payment
            .postings
            .get_mut(&resolution.posting_id)
            .expect("payment");
        amount.amount = amount.amount.add(&Q::one());
        wrong_payment
            .settlement_claims
            .get_mut(&resolution.posting_id)
            .expect("resolution")
            .applied_cash = Some(amount.amount.clone());
        assert!(compile_with(&wrong_payment, ledger).is_err());

        // Add a YES and a NO to the producer's decomposition and its derived payment. Native
        // quantity is unchanged, and the cash formula still verifies, but no recorded execution
        // acquired that extra dollar of fixed entitlement. The claim compiler must reject it.
        let mut extra_pair = cash.clone();
        let claim = extra_pair
            .settlement_claims
            .get_mut(&resolution.posting_id)
            .expect("resolution");
        claim.bound_yes_claim = Some(claim.bound_yes_claim.as_ref().expect("YES").add(&Q::one()));
        claim.bound_no_claim = Some(claim.bound_no_claim.as_ref().expect("NO").add(&Q::one()));
        let amount = extra_pair
            .postings
            .get_mut(&resolution.posting_id)
            .expect("payment");
        amount.amount = amount.amount.add(&Q::one());
        claim.applied_cash = Some(amount.amount.clone());
        let inputs = extra_pair
            .posting_inputs
            .get_mut(&resolution.posting_id)
            .expect("cash inputs");
        for (field, value) in &mut inputs.inputs {
            if field == "yes_claim" || field == "no_claim" {
                *value = value.add(&Q::one());
            }
        }
        let declaration = view.posting_formula(origin, inputs).expect("cash law");
        let VenueTermRule::PostingFormula(formula) = &declaration.rule else {
            unreachable!()
        };
        extra_pair
            .occurrences
            .get_mut(&cause.occurrence_id)
            .expect("cash occurrence")
            .inputs = formula
            .inputs
            .iter()
            .map(|field| native_input(inputs, field).expect("cash field").clone())
            .collect();
        assert!(matches!(
            check_posting_term(
                &TermPosting {
                    occurrence_id: cause.occurrence_id,
                    term_id: cause.term_id,
                    amount: extra_pair.postings[&resolution.posting_id].amount.clone(),
                },
                &extra_pair.occurrences[&cause.occurrence_id],
                &extra_pair.published_posting_terms[&cause.term_id].0,
            ),
            exact::certificate::Verdict::Established { .. }
        ));
        assert!(matches!(compile_with(&extra_pair, ledger), Err(reason)
            if reason == "settlement decomposition disagrees with the compiled YES/NO rights"));

        // Move a real execution onto the resolution's time in both ledger views. The native
        // amounts and laws remain intact; without a distinct ordering witness it cannot be
        // used to acquire the claim discharged by that resolution.
        let mut simultaneous_positions = ledger.clone();
        let mut simultaneous_cash = cash.clone();
        let execution = simultaneous_positions
            .posting_inputs
            .values_mut()
            .find(|input| input.kind == "execution_position" && input.listing == resolution.listing)
            .expect("native execution");
        execution.effective_at = resolution.effective_at.clone();
        simultaneous_cash
            .posting_inputs
            .values_mut()
            .find(|input| {
                input.kind == "execution_principal" && input.record_id == execution.record_id
            })
            .expect("native principal")
            .effective_at = resolution.effective_at.clone();
        assert!(
            matches!(compile_with(&simultaneous_cash, &simultaneous_positions), Err(reason)
            if reason == "native execution and settlement chronology is not established")
        );
    }
}
