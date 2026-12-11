//! Source-owned claims and cash transitions at one recorded cut.
//!
//! A determination fixes a claim's amount. A keeper cash posting performs its payment term.
//! A position posting changes the holding. These are separate facts, even when a venue sends
//! them in one response. The reader retains the governing corpus and exact named-input cash
//! expressions without turning an ordinary payout condition into an unconditional joint law.

use std::collections::{BTreeMap, BTreeSet};

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::{Occurrence, PostingTerm, TermPosting, check_posting_term};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Scoped, Source};
use exact::num::{Mag, Q};
use exact::opt::Opt;
use exact::policy_operator::{SymbolicPosting, constant_expression, posting_expression};
use exact::schema::{Param, SourceVersion};
use exact::unit::{Denominator, Dimension};
use view::source::ConservationEvidence;
use view::terms::{
    TermParameterQuery, build_term_context, is_term_active_at, scope_specificity, select_venue_term,
};
use view::{
    Key, Listing, OccurrenceSource, PayoutFix, PositionRecord, PostingFormulaSpec, PostingInputs,
    PostingRecord, TermCitation, VenueTermRecord, VenueTermRule, View, scoped_key,
};

use crate::corpus::{Corpus, Document, Reference, Rulebook, SourceEvidence};
use crate::source_text::{PassageText, SourceText};

/// The full acquired governing scope, including reverse governance. Documents keep immutable
/// original bytes; PDF passages also identify their extracted layer. An acquisition or reading
/// requirement is retained here and is never represented as a possible financial world.
pub struct GoverningScope {
    pub documents: Vec<Document>,
    pub references: Vec<Reference>,
    pub served: Vec<SourceEvidence>,
    pub owed: Vec<Source>,
    pub disputed: Vec<Source>,
    pub unread: Vec<SourceVersion>,
}

impl GoverningScope {
    fn of(book: &Rulebook<'_>, corpus: &Corpus) -> Self {
        let scope = book.close(corpus);
        Self {
            documents: scope
                .documents
                .iter()
                .map(|document| (*document).clone())
                .collect(),
            references: scope
                .references
                .iter()
                .map(|reference| (*reference).clone())
                .collect(),
            unread: scope
                .unread
                .iter()
                .map(|document| document.version().clone())
                .collect(),
            served: scope.served,
            owed: scope.owed,
            disputed: scope.disputed,
        }
    }
}

/// Source versions and verbatim passages supporting one already interpreted declarative law.
/// These prove custody and applicability of the declaration, not the correctness of a new
/// interpretation of prose. Its original expression and input meanings remain visible.
pub struct LawSource {
    pub document: Document,
    pub passages: Vec<PassageText>,
    pub records: Vec<Mag>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum SourceFault {
    Uncited {
        term: String,
    },
    Missing {
        term: String,
        version: SourceVersion,
    },
    Competing {
        term: String,
        source: Source,
    },
    Superseded {
        term: String,
        version: SourceVersion,
    },
    Text {
        term: String,
        version: SourceVersion,
        reason: String,
    },
    Passage {
        term: String,
        version: SourceVersion,
    },
}

/// All active declarations are retained. Equally specific competing laws remain distinct;
/// iteration order never gives one precedence. The source compiler binds the named inputs to
/// world quantities before the pure exact kernel evaluates the amount expression.
pub struct PostingLaw {
    pub declaration: VenueTermRecord,
    pub formula: PostingFormulaSpec,
    pub sources: Result<Vec<LawSource>, SourceFault>,
}

/// A source question keeps its account, native control fields and temporal query together.
/// The answer refers to the original immutable law table; it confers no policy authority.
pub struct PostingLawQuery<'a> {
    pub origin: &'a str,
    pub account: Option<&'a str>,
    pub listing: &'a Agreement,
    pub kind: &'a str,
    pub tags: &'a [(String, String)],
    pub parameters: TermParameterQuery<'a>,
}

pub struct ResolvedPostingLaw<'a> {
    pub index: usize,
    pub law: &'a PostingLaw,
    pub parameter_sources: Vec<SourceVersion>,
}

impl PostingLaw {
    /// Bind every original input name exactly once. The result retains the source AST;
    /// evaluation and substitution remain in the pure exact kernel.
    pub fn symbolic_posting(
        &self,
        index: usize,
        occurrence_id: u64,
        values: &BTreeMap<&str, ScalarExpr<usize>>,
    ) -> Result<SymbolicPosting, String> {
        let inputs = self
            .formula
            .inputs
            .iter()
            .map(|name| {
                values.get(name.as_str()).cloned().ok_or_else(|| {
                    format!("{}: original input {name} is unbound", self.declaration.id)
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let id = u64::try_from(index)
            .map_err(|_| "source law index exceeds its native identity")?
            .checked_add(1)
            .ok_or("source law index exceeds its native identity")?;
        Ok(SymbolicPosting {
            occurrence_id,
            occurs: constant_expression(&Q::one()),
            term: PostingTerm {
                id,
                input_count: self.formula.inputs.len(),
                expression: self.formula.expression.clone(),
            },
            inputs,
        })
    }

    pub fn bound_expression(
        &self,
        index: usize,
        values: &BTreeMap<&str, ScalarExpr<usize>>,
    ) -> Result<ScalarExpr<usize>, String> {
        match posting_expression(&self.symbolic_posting(index, 0, values)?) {
            Opt::Some { value } => Ok(value),
            Opt::None => Err(format!(
                "{}: source expression has an invalid input coordinate",
                self.declaration.id
            )),
        }
    }
}

fn cite_span(
    text: &SourceText<'_>,
    page: usize,
    range: std::ops::Range<usize>,
    term: &str,
    version: &SourceVersion,
) -> Result<PassageText, SourceFault> {
    text.cite(page, range).map_err(|_| SourceFault::Passage {
        term: term.to_owned(),
        version: version.clone(),
    })
}

/// Resolve a complete verbatim quotation to its byte addresses. This is citation identity,
/// not a classifier over words in a document; no financial meaning is inferred from a match.
fn quotation_offsets<'a>(text: &'a str, quotation: &'a str) -> impl Iterator<Item = usize> + 'a {
    text.char_indices().filter_map(move |(index, _)| {
        (text[index..].get(..quotation.len()) == Some(quotation)).then_some(index)
    })
}

fn anchored_passages(
    document: &Document,
    citation: &TermCitation,
    term: &str,
) -> Result<Vec<PassageText>, SourceFault> {
    let version = document.version();
    let text = SourceText::read(document).map_err(|error| SourceFault::Text {
        term: term.to_owned(),
        version: version.clone(),
        reason: error.to_string(),
    })?;
    if citation.from.is_empty() || citation.through.is_empty() {
        return Err(SourceFault::Passage {
            term: term.to_owned(),
            version: version.clone(),
        });
    }
    let mut passages = Vec::new();
    // Every occurrence of a declared anchor is retained. A repeated heading does not authorize
    // selecting whichever occurrence would be convenient for the caller's interpretation.
    for start_page in 1..=text.page_count() {
        let page = text.page(start_page).expect("a declared text page exists");
        for start in quotation_offsets(page, &citation.from) {
            let minimum_end = start + citation.from.len();
            let mut ending = None;
            for end_page in start_page..=text.page_count() {
                let end_text = text.page(end_page).expect("a declared text page exists");
                let search_from = if end_page == start_page { start } else { 0 };
                if let Some(offset) = quotation_offsets(&end_text[search_from..], &citation.through)
                    .find(|offset| {
                        end_page != start_page
                            || search_from + offset + citation.through.len() >= minimum_end
                    })
                {
                    ending = Some((end_page, search_from + offset + citation.through.len()));
                    break;
                }
            }
            let Some((end_page, end)) = ending else {
                continue;
            };
            for at in start_page..=end_page {
                let page_text = text.page(at).expect("a declared text page exists");
                let from = if at == start_page { start } else { 0 };
                let through = if at == end_page { end } else { page_text.len() };
                let passage = cite_span(&text, at, from..through, term, version)?;
                if !passages.contains(&passage) {
                    passages.push(passage);
                }
            }
        }
    }
    if passages.is_empty() {
        Err(SourceFault::Passage {
            term: term.to_owned(),
            version: version.clone(),
        })
    } else {
        Ok(passages)
    }
}

fn law_sources(view: &View, law: &VenueTermRecord) -> Result<Vec<LawSource>, SourceFault> {
    if law.provenance.is_empty() {
        return Err(SourceFault::Uncited {
            term: law.id.clone(),
        });
    }
    law.provenance
        .iter()
        .map(|citation| {
            let source = Source::of(Scoped::of(
                b"governing-document",
                citation.doc_key.as_bytes(),
            ));
            let version = SourceVersion {
                source: source.clone(),
                digest: citation.sha256.clone(),
            };
            let lineage = view
                .source_lineage(&source)
                .ok_or_else(|| SourceFault::Missing {
                    term: law.id.clone(),
                    version: version.clone(),
                })?;
            if lineage.has_conflict() {
                return Err(SourceFault::Competing {
                    term: law.id.clone(),
                    source,
                });
            }
            let active = lineage.active().ok_or_else(|| SourceFault::Missing {
                term: law.id.clone(),
                version: version.clone(),
            })?;
            if active.version != version {
                return Err(SourceFault::Superseded {
                    term: law.id.clone(),
                    version,
                });
            }
            let retained = view
                .retained_source(&version)
                .ok_or_else(|| SourceFault::Missing {
                    term: law.id.clone(),
                    version: version.clone(),
                })?;
            let document =
                Document::of(version.clone(), retained.shared_bytes()).map_err(|_| {
                    SourceFault::Missing {
                        term: law.id.clone(),
                        version,
                    }
                })?;
            let passages = anchored_passages(&document, citation, &law.id)?;
            let mut records = view.venue_term_records(&law.origin, &law.id).to_vec();
            if !records.contains(&active.record) {
                records.push(active.record.clone());
            }
            Ok(LawSource {
                document,
                passages,
                records,
            })
        })
        .collect()
}

pub struct Claim {
    pub origin: String,
    pub listing: Agreement,
    pub declaration: Option<Listing>,
    pub governing: Option<GoverningScope>,
    /// All native amount/finality evidence, including preliminary and disputed observations.
    pub determination: Option<PayoutFix>,
    /// Indices into `Continuation::laws`, grouped by the source's own posting-kind name.
    pub laws: BTreeMap<String, Vec<usize>>,
}

/// A fixed unit payout, with the amount's original record and its finalization ancestry.
/// This is an entitlement. It has no cash-release timestamp and cannot itself credit a pool.
pub struct FixedCash {
    pub amount_per_contract: Q,
    pub asset: Asset,
    pub basis: Option<exact::schema::FixBasis>,
    pub records: Vec<Mag>,
    pub observed_at: view::Stamp,
}

impl Claim {
    pub fn fixed_cash(&self, asset: &Asset) -> Option<FixedCash> {
        let fix = self.determination.as_ref()?;
        if fix.preliminary
            || fix.disputed
            || fix.listing != self.listing
            || !matches!(fix.unit.numerator(), Dimension::Asset { asset: named } if named == asset)
            || !matches!(
                fix.unit.denominator(),
                Denominator::Of {
                    dimension: Dimension::Count
                }
            )
        {
            return None;
        }
        Some(FixedCash {
            amount_per_contract: fix.unit.quantity(&fix.value),
            asset: asset.clone(),
            basis: fix.basis,
            records: fix.records.clone(),
            observed_at: fix.stamp,
        })
    }

    /// Calendar and timing declarations remain in their publisher's terms. A close date,
    /// determination date, or usual settlement delay is not a guaranteed cash-recovery bound.
    pub fn parameters(&self) -> Option<&[Param]> {
        self.declaration
            .as_ref()
            .map(|listing| listing.params.as_slice())
    }
}

/// The exact occurrence/term application underlying a reconciled cash movement. Public
/// accessors expose the proof inputs; only this source reader constructs the receipt.
pub struct CashDischarge {
    asset: Asset,
    posting: PostingRecord,
    inputs: PostingInputs,
    occurrence: Occurrence,
    term: PostingTerm,
    term_source: SourceVersion,
    native_sources: Vec<OccurrenceSource>,
}

impl CashDischarge {
    pub fn asset(&self) -> &Asset {
        &self.asset
    }
    pub fn posting(&self) -> &PostingRecord {
        &self.posting
    }
    pub fn inputs(&self) -> &PostingInputs {
        &self.inputs
    }
    pub fn occurrence(&self) -> &Occurrence {
        &self.occurrence
    }
    pub fn term(&self) -> &PostingTerm {
        &self.term
    }
    pub fn term_source(&self) -> &SourceVersion {
        &self.term_source
    }
    pub fn native_sources(&self) -> &[OccurrenceSource] {
        &self.native_sources
    }
}

/// Holdings and reconciled cash are orthogonal. Settling part of a holding does not dispose of
/// later fills or prove that the whole account's position inventory is empty.
pub struct AccountContinuation {
    pub origin: String,
    pub account: String,
    pub positions: Vec<PositionRecord>,
    pub conservation: ConservationEvidence,
    /// Original custody movements retain the asset claim even when it leaves the spendable
    /// wallet. A completed wallet assessment is not an observation of the remaining claim.
    pub custody: Vec<view::CustodyTransition>,
    discharges: Result<Vec<CashDischarge>, Vec<DischargeFault>>,
    settlements: Vec<SettlementApplication>,
}

impl AccountContinuation {
    pub fn cash_discharges(&self) -> Result<&[CashDischarge], &[DischargeFault]> {
        self.discharges.as_deref().map_err(Vec::as_slice)
    }

    /// Every original settlement cause survives a zero current position. Applications are
    /// joined by native record/listing identity, never by an amount or the current inventory.
    pub fn settlements(&self) -> &[SettlementApplication] {
        &self.settlements
    }
}

pub struct SettlementApplication {
    pub native: view::SettlementOccurrence,
    /// An index into this account's independently checked cash receipts, for each original
    /// cash component. Missing/refuted/partial applications retain `None` at that component.
    cash_receipts: Vec<Option<usize>>,
    cash_terms: Vec<Option<SettlementCashTerm>>,
}

pub struct SettlementCashTerm {
    pub occurrence: Occurrence,
    pub term: PostingTerm,
    pub source: SourceVersion,
}

impl SettlementApplication {
    pub fn cash_receipts(&self) -> &[Option<usize>] {
        &self.cash_receipts
    }

    pub fn cash_terms(&self) -> &[Option<SettlementCashTerm>] {
        &self.cash_terms
    }

    /// This establishes application of the recorded cash components only. Position closure,
    /// the amount of a different claim and payment time remain independent source facts.
    pub fn cash_applied(&self) -> bool {
        !self.native.cash.is_empty()
            && self.cash_receipts.len() == self.native.cash.len()
            && self.cash_receipts.iter().all(Option::is_some)
    }
}

pub enum DischargeFault {
    AccountConservation,
    CashPosting {
        asset: Asset,
        posting_id: String,
    },
    PostingBinding {
        asset: Asset,
        posting_id: String,
    },
    Occurrence {
        asset: Asset,
        posting_id: String,
    },
    GoverningTerm {
        asset: Asset,
        posting_id: String,
    },
    NativeSource {
        asset: Asset,
        posting_id: String,
    },
    Application {
        asset: Asset,
        posting_id: String,
        verdict: Verdict<Q>,
    },
}

pub struct Continuation {
    pub cut: Mag,
    pub claims: BTreeMap<(String, Key), Claim>,
    pub accounts: Vec<AccountContinuation>,
    pub laws: Vec<PostingLaw>,
}

fn applicable_laws(
    laws: &[PostingLaw],
    origin: &str,
    listing: Option<&Listing>,
    agreement: &Agreement,
) -> BTreeMap<String, Vec<usize>> {
    let Ok(code) = std::str::from_utf8(agreement.id().code()) else {
        return BTreeMap::new();
    };
    let context = build_term_context(code, listing, &[]);
    let mut found: BTreeMap<String, (usize, Vec<usize>)> = BTreeMap::new();
    for (index, law) in laws.iter().enumerate() {
        if law.declaration.origin != origin {
            continue;
        }
        let Some(specificity) = scope_specificity(&law.declaration.scope, None, &context) else {
            continue;
        };
        match found.get_mut(&law.formula.posting_kind) {
            Some((score, indices)) if *score == specificity => indices.push(index),
            Some((score, _)) if *score > specificity => (),
            Some((score, indices)) => {
                *score = specificity;
                *indices = vec![index];
            }
            None => {
                found.insert(law.formula.posting_kind.clone(), (specificity, vec![index]));
            }
        }
    }
    found
        .into_iter()
        .map(|(kind, (_, indices))| (kind, indices))
        .collect()
}

fn discharges(
    view: &View,
    origin: &str,
    account: &str,
) -> Result<Vec<CashDischarge>, Vec<DischargeFault>> {
    let mut found = Vec::new();
    let mut faults = Vec::new();
    for ledger in view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == origin && ledger.account == account)
    {
        for (id, inputs) in &ledger.posting_inputs {
            let Some(posting) = ledger.postings.get(id) else {
                faults.push(DischargeFault::CashPosting {
                    asset: ledger.asset.clone(),
                    posting_id: id.clone(),
                });
                continue;
            };
            let Some(binding) = ledger
                .posting_terms
                .get(id)
                .filter(|binding| inputs.occurrence_id == binding.occurrence_id)
            else {
                faults.push(DischargeFault::PostingBinding {
                    asset: ledger.asset.clone(),
                    posting_id: id.clone(),
                });
                continue;
            };
            let Some(occurrence) = ledger.occurrences.get(&binding.occurrence_id) else {
                faults.push(DischargeFault::Occurrence {
                    asset: ledger.asset.clone(),
                    posting_id: id.clone(),
                });
                continue;
            };
            let Some((term, source)) = ledger
                .published_posting_terms
                .get(&binding.term_id)
                .filter(|(_, source)| view.has_retained_source(source))
            else {
                faults.push(DischargeFault::GoverningTerm {
                    asset: ledger.asset.clone(),
                    posting_id: id.clone(),
                });
                continue;
            };
            let Some(native_sources) = ledger
                .occurrence_sources
                .get(&binding.occurrence_id)
                .filter(|sources| {
                    sources.iter().any(|record| {
                        record.record_id == inputs.record_id
                            && view.has_retained_source(&record.source)
                    })
                })
            else {
                faults.push(DischargeFault::NativeSource {
                    asset: ledger.asset.clone(),
                    posting_id: id.clone(),
                });
                continue;
            };
            let application = TermPosting {
                occurrence_id: binding.occurrence_id,
                term_id: binding.term_id,
                amount: posting.amount.clone(),
            };
            match check_posting_term(&application, occurrence, term) {
                Verdict::Established { .. } => found.push(CashDischarge {
                    asset: ledger.asset.clone(),
                    posting: posting.clone(),
                    inputs: inputs.clone(),
                    occurrence: occurrence.clone(),
                    term: term.clone(),
                    term_source: source.clone(),
                    native_sources: native_sources.clone(),
                }),
                verdict @ (Verdict::Rejected { .. } | Verdict::Refuted { .. }) => {
                    faults.push(DischargeFault::Application {
                        asset: ledger.asset.clone(),
                        posting_id: id.clone(),
                        verdict,
                    });
                }
            }
        }
    }
    if faults.is_empty() {
        Ok(found)
    } else {
        Err(faults)
    }
}

impl Continuation {
    pub fn resolve_posting_law<'a>(
        &'a self,
        view: &View,
        query: &PostingLawQuery<'_>,
    ) -> Result<ResolvedPostingLaw<'a>, String> {
        let key = (query.origin.to_owned(), scoped_key(query.listing.id()));
        if !self.claims.contains_key(&key) {
            return Err(format!(
                "{}: native claim is absent from the retained continuation",
                query.origin
            ));
        }
        let (context, parameter_sources) = view
            .venue_term_context_query(
                query.origin,
                query.account,
                query.listing,
                query.parameters,
                query.tags,
            )
            .map_err(|reason| format!("{}: {}: {reason}", query.origin, query.kind))?;
        let selected = select_venue_term(
            self.laws.iter().map(|law| &law.declaration),
            query.origin,
            None,
            &context,
            query.parameters.at(),
            |rule| match rule {
                VenueTermRule::PostingFormula(formula) if formula.posting_kind == query.kind => {
                    Some(formula)
                }
                VenueTermRule::PostingFormula(_)
                | VenueTermRule::FeeFormula(_)
                | VenueTermRule::OrderFeeFold(_)
                | VenueTermRule::Rebate(_)
                | VenueTermRule::BalancePrecision { .. }
                | VenueTermRule::LeastFill { .. }
                | VenueTermRule::PriceTick { .. }
                | VenueTermRule::ContractSpec(_)
                | VenueTermRule::OrderEndpoints(_)
                | VenueTermRule::RateQuota(_)
                | VenueTermRule::SharedBookMirror(_)
                | VenueTermRule::CashHistoryStreams(_)
                | VenueTermRule::FeedManifest(_) => None,
            },
        )
        .map_err(|reason| format!("{}: {}: {reason}", query.origin, query.kind))?;
        let (declaration, _) = selected.ok_or_else(|| {
            format!(
                "{}: no applicable source {} expression",
                query.origin, query.kind
            )
        })?;
        let (index, law) = self
            .laws
            .iter()
            .enumerate()
            .find(|(_, law)| std::ptr::eq(&law.declaration, declaration))
            .ok_or("selected posting law left its immutable source table")?;
        if law.sources.is_err() {
            return Err(format!(
                "{}: original source passages are not established",
                law.declaration.id
            ));
        }
        Ok(ResolvedPostingLaw {
            index,
            law,
            parameter_sources,
        })
    }

    /// Read the supplied native scope together with *every* recorded holding, book, and RFQ.
    /// No open-book filter can make a closed or halted claim disappear from owned exposure.
    /// The supplied declarations can enlarge the scope, never shrink recorded ownership.
    pub fn at(
        view: &View,
        corpus: &Corpus,
        at: &UtcInstant,
        declared: impl IntoIterator<Item = (String, Agreement)>,
    ) -> Self {
        let laws: Vec<_> = view
            .venue_terms()
            .values()
            .filter_map(|record| {
                if !is_term_active_at(record, at) {
                    return None;
                }
                let VenueTermRule::PostingFormula(formula) = &record.rule else {
                    return None;
                };
                Some(PostingLaw {
                    declaration: record.clone(),
                    formula: formula.clone(),
                    sources: law_sources(view, record),
                })
            })
            .collect();
        let positions = view.positions();
        let account_names: BTreeSet<_> = view
            .accounts()
            .keys()
            .map(|(origin, account, _)| (origin.clone(), account.clone()))
            .chain(view.all_account_positions().keys().cloned())
            .chain(
                positions
                    .values()
                    .map(|position| (position.origin.clone(), position.account.clone())),
            )
            .collect();
        let mut settlements: BTreeMap<_, _> = account_names
            .iter()
            .map(|(origin, account)| {
                (
                    (origin.clone(), account.clone()),
                    view.settlement_occurrences(origin, account),
                )
            })
            .collect();
        let mut scope: BTreeMap<(String, Key), Agreement> = declared
            .into_iter()
            .map(|(origin, listing)| ((origin, scoped_key(listing.id())), listing))
            .collect();
        for ((origin, _), book) in view.books() {
            scope.insert(
                (origin.clone(), scoped_key(book.listing.id())),
                book.listing.clone(),
            );
        }
        for ((origin, _), quote) in view.top_quotes() {
            scope.insert(
                (origin.clone(), scoped_key(quote.listing.id())),
                quote.listing.clone(),
            );
        }
        for position in positions.values() {
            scope.insert(
                (position.origin.clone(), scoped_key(position.listing.id())),
                position.listing.clone(),
            );
        }
        for ((origin, _), rfq) in view.open_rfqs() {
            scope.insert(
                (origin.clone(), scoped_key(rfq.listing.id())),
                rfq.listing.clone(),
            );
        }
        for ((origin, _), rows) in &settlements {
            for settlement in rows {
                scope.insert(
                    (origin.clone(), scoped_key(settlement.listing.id())),
                    settlement.listing.clone(),
                );
            }
        }
        let claims = scope
            .into_iter()
            .map(|(key, listing)| {
                let book = Rulebook::listing(view, &listing);
                let governing = book.as_ref().map(|book| GoverningScope::of(book, corpus));
                let declaration = book.map(|book| book.listing);
                let bindings = applicable_laws(&laws, &key.0, declaration.as_ref(), &listing);
                let claim = Claim {
                    origin: key.0.clone(),
                    determination: view.payout_fix(&listing).cloned(),
                    listing,
                    declaration,
                    governing,
                    laws: bindings,
                };
                (key, claim)
            })
            .collect();
        let accounts = account_names
            .into_iter()
            .map(|(origin, account)| {
                let conservation = view.conservation_evidence(&origin, &account);
                let discharges = if matches!(conservation.verdict, Verdict::Established { .. }) {
                    discharges(view, &origin, &account)
                } else {
                    Err(vec![DischargeFault::AccountConservation])
                };
                let settlements = settlements
                    .remove(&(origin.clone(), account.clone()))
                    .expect("the complete source account scope owns its settlement rows")
                    .into_iter()
                    .map(|native| {
                        let cash_receipts = native
                            .cash
                            .iter()
                            .map(|application| {
                                if !matches!(application.check, Verdict::Established { .. }) {
                                    return None;
                                }
                                let receipt = match &discharges {
                                    Ok(receipts) => receipts,
                                    Err(_) => return None,
                                };
                                let mut matching =
                                    receipt.iter().enumerate().filter(|(_, receipt)| {
                                        receipt.asset == application.asset
                                            && receipt.inputs.record_id == native.record_id
                                            && receipt.inputs.listing == native.listing
                                            && receipt.inputs.posting_id
                                                == application.inputs.posting_id
                                            && receipt.inputs.occurrence_id
                                                == application.inputs.occurrence_id
                                    });
                                let (index, _) = matching.next()?;
                                if matching.next().is_some() {
                                    None
                                } else {
                                    Some(index)
                                }
                            })
                            .collect();
                        let cash_terms = native
                            .cash
                            .iter()
                            .map(|application| {
                                let (occurrence, term, source) =
                                    view.bind_posting_inputs(&origin, &application.inputs)?;
                                Some(SettlementCashTerm {
                                    occurrence,
                                    term,
                                    source,
                                })
                            })
                            .collect();
                        SettlementApplication {
                            native,
                            cash_receipts,
                            cash_terms,
                        }
                    })
                    .collect();
                AccountContinuation {
                    positions: positions
                        .values()
                        .filter(|position| position.origin == origin && position.account == account)
                        .map(|position| (*position).clone())
                        .collect(),
                    custody: view.custody_transitions(&origin, &account),
                    origin,
                    account,
                    conservation,
                    discharges,
                    settlements,
                }
            })
            .collect();
        Self {
            cut: view.cut(),
            claims,
            accounts,
            laws,
        }
    }
}
