//! Compile recorded native occurrences against source-attributed posting declarations.
//!
//! Native decoders supply quantities, prices and directions; they do not supply expected
//! posting amounts. This compiler only binds those inputs to an applicable retained term.
//! `exact::conservation` evaluates it against the independently recorded keeper amount.
//! Cursor completion is deliberately absent from this module's evidence vocabulary.

use exact::conservation::{Occurrence, PostingTerm};
use exact::name::{Quantity, Scoped, Source};
use exact::schema::{Param, ParamValue, SourceVersion};
use view::{
    AccountFact, Event, PositionFact, PostingInputs, RetainedSourceDocument, VenueTermRecord,
    VenueTermRule, View,
};

/// Domain-separated deterministic identities survive pagination, restart and repeated delivery.
/// The view also checks the full native identity and rejects conflicting integer identities.
pub use view::source::evidence_identity as identity;

/// Retain the exact raw frame once and bind every decoded posting occurrence to it. A frame's
/// content identity is part of its source name, so successive account pages are observations,
/// not accidental competing revisions of one governing document.
pub fn retain_native_sources(
    origin: &str,
    channel: &str,
    account: &str,
    payload: &[u8],
    events: &mut Vec<Event>,
) {
    let digest = view::source::sha256_digest(payload);
    let hex = String::from_utf8(digest.lower_hex()).expect("hex is UTF-8");
    let code = format!("{origin}/{account}/{channel}/{hex}");
    let document = RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"venue-frame", code.as_bytes())),
        payload.to_vec(),
    );
    let source = document.version().clone();
    let mut evidence = Vec::new();
    let mut statement = false;
    for event in events.iter_mut() {
        match event {
            // The period statement identifies the keeper even when it
            // contains no current balance and no new postings.
            Event::AccountTerms { account, scope, params, .. }
                if *scope == view::state::keeper::statement_identity(account) =>
            {
                params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"statement_source")),
                    value: ParamValue::Source { source: source.source.clone() },
                });
                statement = true;
            }
            Event::BalanceAttested {
                origin,
                account,
                asset,
                ..
            } => {
                evidence.push(Event::AccountEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: asset.clone(),
                    fact: AccountFact::AttestationSource {
                        source: source.clone(),
                    },
                });
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact: AccountFact::PostingInputs { posting },
            } => {
                evidence.push(Event::AccountEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource {
                        occurrence_id: posting.occurrence_id,
                        source: source.clone(),
                        record_id: posting.record_id.clone(),
                    },
                });
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact: AccountFact::OrderFeeInputs(inputs),
            } => {
                evidence.push(Event::AccountEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource {
                        occurrence_id: inputs.occurrence_id,
                        source: source.clone(),
                        record_id: inputs.record_id.clone(),
                    },
                });
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact: AccountFact::SettlementClaim(claim),
            } => {
                evidence.push(Event::AccountEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource {
                        occurrence_id: claim.occurrence_id,
                        source: source.clone(),
                        record_id: claim.record_id.clone(),
                    },
                });
            }
            Event::PositionEvidence {
                origin,
                account,
                fact: PositionFact::PostingInputs { posting },
            } => {
                evidence.push(Event::PositionEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    fact: PositionFact::OccurrenceSource {
                        occurrence_id: posting.occurrence_id,
                        source: source.clone(),
                        record_id: posting.record_id.clone(),
                    },
                });
            }
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => {}
        }
    }
    if statement || !evidence.is_empty() {
        events.push(document.into_stored_account_event(origin, account));
        events.append(&mut evidence);
    }
}

pub fn retained_governing_source(
    view: &View,
    declaration: &VenueTermRecord,
) -> Option<SourceVersion> {
    view.retained_governing_source(declaration)
}

fn compile_one(
    view: &View,
    origin: &str,
    posting: &PostingInputs,
) -> Option<(Occurrence, PostingTerm, SourceVersion)> {
    let declaration = view.posting_formula(origin, posting)?;
    let VenueTermRule::PostingFormula(formula) = &declaration.rule else {
        return None;
    };
    let source = retained_governing_source(view, declaration)?;
    let mut inputs = Vec::new();
    for name in &formula.inputs {
        let mut matching = posting.inputs.iter().filter(|(field, _)| field == name);
        inputs.push(matching.next()?.1.clone());
        if matching.next().is_some() {
            return None;
        }
    }
    // Reject unused raw values too: changes to the decoder's semantic input contract must be
    // reviewed alongside the declaration, rather than silently altering its interpretation.
    if inputs.len() != posting.inputs.len() {
        return None;
    }
    let digest = String::from_utf8(source.digest.lower_hex()).expect("hex is UTF-8");
    let term_id = identity(&["posting-term", origin, &declaration.id, &digest]);
    Some((
        Occurrence {
            id: posting.occurrence_id,
            inputs,
        },
        PostingTerm {
            id: term_id,
            input_count: formula.inputs.len(),
            expression: formula.expression.clone(),
        },
        source,
    ))
}

/// Revisit pending inputs when account records or governing sources arrive. Missing time,
/// provenance, applicability or inputs leave a precise unbound posting; they never acquire a
/// fallback formula or an expected amount copied from the keeper.
pub fn compile_pending(view: &View) -> Vec<Event> {
    let mut events = Vec::new();
    for ledger in view.accounts().values() {
        for posting in ledger.posting_inputs.values() {
            if ledger.posting_terms.contains_key(&posting.posting_id) {
                continue;
            }
            let Some((occurrence, term, source)) = compile_one(view, &ledger.origin, posting)
            else {
                continue;
            };
            let term_id = term.id;
            for fact in [
                AccountFact::Occurrence { occurrence },
                AccountFact::PostingTerm { term, source },
                AccountFact::PostingCause {
                    posting_id: posting.posting_id.clone(),
                    occurrence_id: posting.occurrence_id,
                    term_id,
                    order_id: posting.order_id.clone(),
                },
            ] {
                events.push(Event::AccountEvidence {
                    origin: ledger.origin.clone(),
                    account: ledger.account.clone(),
                    asset: ledger.asset.clone(),
                    fact,
                });
            }
        }
    }
    for ((origin, account), ledger) in view.all_account_positions() {
        for posting in ledger.posting_inputs.values() {
            if ledger.posting_terms.contains_key(&(
                view::scoped_key(posting.listing.id()),
                posting.posting_id.clone(),
            )) {
                continue;
            }
            let Some((occurrence, term, source)) = compile_one(view, origin, posting) else {
                continue;
            };
            let term_id = term.id;
            for fact in [
                PositionFact::Occurrence { occurrence },
                PositionFact::PostingTerm { term, source },
                PositionFact::PostingCause {
                    listing: posting.listing.clone(),
                    posting_id: posting.posting_id.clone(),
                    occurrence_id: posting.occurrence_id,
                    term_id,
                },
            ] {
                events.push(Event::PositionEvidence {
                    origin: origin.clone(),
                    account: account.clone(),
                    fact,
                });
            }
        }
    }
    events
}

/// The governing documents a set of declarations cites, as the original bytes archived beside
/// them (`<sources_dir>/../evidence/<file>`). A declaration is recorded with every document it
/// cites or not at all: a cited file that is absent, or whose bytes are not the version cited,
/// is an error naming the term and the citation, because a term recorded without its document
/// can never be applied (the clearing domain and conservation read the retained bytes). Text
/// posting terms additionally check their citation anchors when compiled. Binary governing
/// artifacts retain their original bytes, not a text approximation.
pub fn archived_documents(
    sources_dir: &std::path::Path,
    declarations: &[Event],
) -> Result<Vec<Event>, crate::DecodeError> {
    let mut events = Vec::new();
    let mut retained = std::collections::BTreeSet::new();
    let mut verified = std::collections::BTreeSet::new();
    for event in declarations {
        let Event::VenueTermDeclared(declaration) = event else {
            continue;
        };
        let refused = |file: &str, detail: String| {
            crate::DecodeError::new(
                declaration.origin.as_str(),
                "venue/terms",
                format!("term {} cites {file}: {detail}", declaration.id),
            )
        };
        for citation in declaration.contract_citations() {
            // A workbook can supply hundreds of passages. Read and hash each
            // cited file/version once per bundle, including every distinct path.
            if !verified.insert((&citation.file, citation.version_key())) {
                continue;
            }
            let rows = sources_dir.parent().ok_or_else(|| {
                refused(
                    &citation.file,
                    format!("{} has no evidence beside it", sources_dir.display()),
                )
            })?;
            let path = rows.join("evidence").join(&citation.file);
            let bytes = std::fs::read(&path)
                .map_err(|cause| refused(&citation.file, format!("{}: {cause}", path.display())))?;
            if view::source::sha256_digest(&bytes) != citation.version.digest {
                return Err(refused(
                    &citation.file,
                    format!("{} is not the cited version", path.display()),
                ));
            }
            if !retained.insert(citation.version_key()) {
                continue;
            }
            events.push(
                RetainedSourceDocument::from_bytes(citation.version.source.clone(), bytes)
                    .into_event(),
            );
        }
    }
    Ok(events)
}
