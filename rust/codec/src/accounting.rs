//! Compile recorded native occurrences against source-attributed posting declarations.
//!
//! Native decoders supply quantities, prices and directions; they do not supply expected
//! posting amounts. This compiler only binds those inputs to an applicable retained term.
//! `exact::conservation` evaluates it against the independently recorded keeper amount.
//! Cursor completion is deliberately absent from this module's evidence vocabulary.

use exact::conservation::{Occurrence, PostingTerm};
use exact::name::{Scoped, Source};
use exact::schema::SourceVersion;
use view::{
    AccountFact, Event, PositionFact, PostingInputs, RetainedSourceDocument, VenueTermRecord,
    View,
};

mod retail;
mod settlement;

/// Domain-separated deterministic identities survive pagination, restart and repeated delivery.
/// The view also checks the full native identity and rejects conflicting integer identities.
pub use view::source::evidence_identity as identity;

/// One identity construction for an original native frame, shared by occurrence and dated
/// agreement-parameter decoders.
pub fn native_document(origin: &str, channel: &str, account: &str, payload: &[u8])
    -> RetainedSourceDocument
{
    let digest = view::source::sha256_digest(payload);
    let hex = String::from_utf8(digest.lower_hex()).expect("hex is UTF-8");
    let code = format!("{origin}/{account}/{channel}/{hex}");
    RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"venue-frame", code.as_bytes())), payload.to_vec())
}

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
    let document = native_document(origin, channel, account, payload);
    let source = document.version().clone();
    let mut evidence = Vec::new();
    let mut retain_determination = false;
    for event in events.iter() {
        match event {
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::ExecutionFeeAssessment { assessment } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: assessment.occurrence_id,
                        record_id: assessment.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::CustodyMovement { movement } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: movement.occurrence_id,
                        record_id: movement.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::BalanceComponentInventory { inventory } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: inventory.occurrence_id,
                        record_id: inventory.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::NativeAccountScope { scope } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: scope.occurrence_id,
                        record_id: scope.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::ValueAttestation { value } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: value.occurrence_id,
                        record_id: value.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::BalanceComponent { component } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: component.occurrence_id,
                        record_id: component.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::OrderFeeStatement { statement } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: statement.occurrence_id,
                        record_id: statement.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::QuoteOrderCommitment { commitment } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: commitment.occurrence_id,
                        record_id: commitment.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::QuoteExecution { execution } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: execution.occurrence_id,
                        record_id: execution.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence { origin, account, asset, fact: AccountFact::OrderCashLeg { leg } } => {
                evidence.push(Event::AccountEvidence { origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                    fact: AccountFact::OccurrenceSource { occurrence_id: leg.occurrence_id,
                        record_id: leg.record_id.clone(), source: source.clone() } });
            }
            Event::AccountEvidence {
                origin, account, asset, fact: AccountFact::MarketPositionStatement { statement },
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                fact: AccountFact::OccurrenceSource { occurrence_id: statement.occurrence_id,
                    record_id: statement.record_id.clone(), source: source.clone() },
            }),
            Event::AccountEvidence {
                origin, account, asset, fact: AccountFact::IssuerTradeQuote { quote },
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                fact: AccountFact::OccurrenceSource { occurrence_id: quote.occurrence_id,
                    record_id: quote.record_id.clone(), source: source.clone() },
            }),
            Event::AccountEvidence {
                origin, account, asset, fact: AccountFact::QuotedTrade { trade },
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                fact: AccountFact::OccurrenceSource {
                    occurrence_id: trade.occurrence_id, source: source.clone(),
                    record_id: trade.record_id.clone(),
                },
            }),
            Event::AccountEvidence {
                origin, account, asset, fact: AccountFact::WalletTradePosting { posting },
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                fact: AccountFact::OccurrenceSource {
                    occurrence_id: posting.occurrence_id, source: source.clone(),
                    record_id: posting.record_id.clone(),
                },
            }),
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
                origin, account, asset, fact: AccountFact::FeePostingInputs { posting },
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(), account: account.clone(), asset: asset.clone(),
                fact: AccountFact::OccurrenceSource {
                    occurrence_id: posting.occurrence_id,
                    source: source.clone(), record_id: posting.record_id.clone(),
                },
            }),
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
            Event::OrderState {
                origin,
                account,
                asset,
                order_id,
                client_order_id,
                terminal,
                filled,
                ..
            } => evidence.push(Event::AccountEvidence {
                origin: origin.clone(),
                account: account.clone(),
                asset: asset.clone(),
                fact: AccountFact::OrderStatement {
                    order_id: order_id.clone(),
                    client_order_id: client_order_id.clone(),
                    terminal: *terminal,
                    executed_quantity: filled.as_ref().map(|quantity| quantity.amount.clone()),
                    source: source.clone(),
                },
            }),
            Event::Determination { .. } => retain_determination = true,
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AgreementTermsRevision { .. }
                | Event::AgreementTermsObservation { .. }
                | Event::AgreementTermsHistory(_)
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::AccountStatement { .. }
            | Event::OrderInventory { .. }
            | Event::PositionEvidence { .. }
            | Event::HistoryWindow { .. }
            | Event::Fill { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => {}
        }
    }
    if !evidence.is_empty() || retain_determination {
        events.push(document.into_event());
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
    view.bind_posting_inputs(origin, posting)
}

/// Revisit pending inputs when account records or governing sources arrive. Missing time,
/// provenance, applicability or inputs leave a precise unbound posting; they never acquire a
/// fallback formula or an expected amount copied from the keeper.
pub fn compile_pending(view: &View) -> Vec<Event> {
    let mut events = retail::compile(view);
    events.extend(settlement::compile(view));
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

/// Emit the same affirmative closure used by reserve refresh. A terminal status without its
/// retained cumulative execution record, complete fills, and reconciled history emits nothing.
pub fn compile_order_closures(view: &View) -> Vec<Event> {
    view.open_reserves().iter().filter_map(|((origin, account, client), reserve)| {
        let posting_ids = view.reconciled_order_postings(origin, account, &reserve.asset, client)?;
        Some(Event::AccountEvidence {
            origin: origin.clone(),
            account: account.clone(),
            asset: reserve.asset.clone(),
            fact: AccountFact::OrderPostingClosure {
                client_order_id: client.clone(),
                posting_ids,
                remaining_debit: exact::num::Q::zero(),
            },
        })
    }).collect()
}

/// Retain locally archived governing documents while loading their declarations. Missing files
/// stay acquisition obligations; bytes with the wrong digest are never retained as support for
/// the requested version. Text posting terms additionally check their citation anchors when
/// compiled. Binary governing artifacts retain their original bytes, not a text approximation.
pub fn archived_documents(sources_dir: &std::path::Path, declarations: &[Event]) -> Vec<Event> {
    let Some(rows) = sources_dir.parent() else {
        return Vec::new();
    };
    let mut events = Vec::new();
    let mut retained = std::collections::BTreeSet::new();
    for event in declarations {
        let Event::VenueTermDeclared(declaration) = event else {
            continue;
        };
        for citation in &declaration.provenance {
            let path = rows.join("evidence").join(&citation.file);
            let Ok(bytes) = std::fs::read(path) else {
                continue;
            };
            if view::source::sha256_digest(&bytes) != citation.sha256 {
                continue;
            }
            if !retained.insert((citation.doc_key.clone(), citation.sha256.bytes().to_vec())) {
                continue;
            }
            events.push(
                RetainedSourceDocument::from_bytes(
                    Source::of(Scoped::of(
                        b"governing-document",
                        citation.doc_key.as_bytes(),
                    )),
                    bytes,
                )
                .into_event(),
            );
        }
    }
    events
}
