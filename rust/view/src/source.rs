//! Content-addressed governing documents retained alongside their source identity.

use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Source};
use exact::num::Q;
use exact::schema::{Digest, Param, Side, SourceVersion};
use sha2::{Digest as _, Sha256};

/// A source version whose digest was computed from its retained bytes.
///
/// The private fields prevent a digest-only observation from being used as retained evidence.
/// This binds bytes to a version; applicability and the interpretation of those bytes remain
/// properties of the governing term and its occurrence-bound compilation.
#[derive(Clone, PartialEq, Eq)]
pub struct RetainedSourceDocument {
    version: SourceVersion,
    bytes: std::sync::Arc<[u8]>,
}

impl RetainedSourceDocument {
    pub fn from_bytes(source: Source, bytes: Vec<u8>) -> Self {
        let digest = sha256_digest(&bytes);
        Self {
            version: SourceVersion { source, digest },
            bytes: bytes.into(),
        }
    }

    /// Represent this retained version through the canonical issuer revision event.
    pub fn into_event(self) -> crate::event::Event {
        let body_len = u64::try_from(self.bytes.len()).expect("retained body length fits u64");
        crate::event::Event::SourceServed {
            source: self.version.source,
            digest: self.version.digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: None,
            body: Some(self.bytes.as_ref().to_vec()),
            body_len: Some(body_len),
            body_stored: false,
        }
    }

    pub fn version(&self) -> &SourceVersion {
        &self.version
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Share these immutable original bytes when another source index retains this version.
    pub fn shared_bytes(&self) -> std::sync::Arc<[u8]> {
        self.bytes.clone()
    }
}

/// Content identity shared by source decoding and retained revision construction.
pub fn sha256_digest(bytes: &[u8]) -> Digest {
    let hash = Sha256::digest(bytes);
    Digest::from_bytes(&hash).expect("SHA-256 produces exactly 32 bytes")
}

/// Stable identities for recorded evidence. Full native identities are retained separately,
/// so a conflicting truncated identity is rejected instead of merging two occurrences.
pub fn evidence_identity(parts: &[&str]) -> u64 {
    let mut bytes = Vec::new();
    for part in parts {
        bytes.extend_from_slice(
            &u64::try_from(part.len())
                .expect("evidence identity length fits u64")
                .to_le_bytes(),
        );
        bytes.extend_from_slice(part.as_bytes());
    }
    let digest = sha256_digest(&bytes);
    u64::from_le_bytes(digest.bytes()[..8].try_into().expect("eight digest bytes"))
}

/// Values read from a native occurrence before comparing any keeper posting. The field names
/// are the decoder's semantic contract with an independently declared posting formula; keeper
/// amounts and charged fees are never substituted for a formula's expected result.
#[derive(Clone, PartialEq, Eq)]
pub struct PostingInputs {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub kind: String,
    pub listing: Agreement,
    pub inputs: Vec<(String, Q)>,
    pub effective_at: Option<UtcInstant>,
    pub order_id: Option<String>,
}

/// Native execution inputs for a stateful fee law. The posted fee is deliberately absent;
/// it remains the separate keeper CashPosting that the exact sequence evaluator checks.
#[derive(Clone, PartialEq, Eq)]
pub struct FeePostingInputs {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub role: crate::terms::TermRole,
    pub terms_at: UtcInstant,
    pub executed_at: UtcInstant,
    pub cumulative_quantity: Option<Q>,
    pub quantity: Q,
    pub native_price: Q,
    pub yes_price: Q,
    pub outlay_price: Q,
    pub is_buy: bool,
    pub context: Vec<(String, String)>,
}

/// An issuer's native order statement reports its completed execution count and separately
/// assessed fees by liquidity role. It does not prescribe a fee for a future execution or
/// allocate the aggregate among the original execution postings.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderFeeStatement {
    pub occurrence_id: u64,
    pub record_id: String,
    pub order_id: String,
    pub terminal: bool,
    pub executed_quantity: Q,
    pub fees: Vec<(crate::terms::TermRole, Q)>,
    pub updated_at: UtcInstant,
}

/// The original execution report's assessed commission, separate from any prospective
/// schedule. Signed negative assessments retain issuer-reported rebates.
#[derive(Clone, PartialEq, Eq)]
pub struct ExecutionFeeAssessment {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub assessed_fee: Q,
    pub executed_at: UtcInstant,
}

/// A privately reported component of an account balance. Components do not replace the
/// independently stated account total or establish transfers between clearing scopes.
#[derive(Clone, PartialEq, Eq)]
pub struct BalanceComponent {
    pub occurrence_id: u64,
    pub record_id: String,
    pub component: Agreement,
    pub subaccount: Option<Agreement>,
    pub exchange: Agreement,
    pub amount: Q,
    pub updated_at: Option<UtcInstant>,
    pub context: Vec<Param>,
}

/// The complete original native component inventory, including its exact member identities.
/// This preserves an empty inventory and prevents individually received rows posing as a list.
#[derive(Clone, PartialEq, Eq)]
pub struct BalanceComponentInventory {
    pub occurrence_id: u64,
    pub record_id: String,
    pub members: Vec<u64>,
}

/// An independently reported private account value retains its native measure and scope.
/// A field called portfolio_value is not silently interpreted as cash or net liquidation.
#[derive(Clone, PartialEq, Eq)]
pub struct AccountValue {
    pub occurrence_id: u64,
    pub record_id: String,
    pub subject: Agreement,
    pub measure: exact::name::Quantity,
    pub value: Q,
    pub unit: exact::unit::UnitSpec,
    pub updated_at: Option<UtcInstant>,
}

/// The account and clearing coordinates stated on an authenticated native order or account
/// record. The caller's desk alias is not any of these issuer identities.
#[derive(Clone, PartialEq, Eq)]
pub struct NativeAccountScope {
    pub occurrence_id: u64,
    pub record_id: String,
    pub owner: Agreement,
    pub account: Agreement,
    pub subaccount: Option<Agreement>,
    pub clearing: Agreement,
    pub context: Vec<Param>,
}

/// A completed issuer transfer confirmation, distinct from the keeper's cash posting.
#[derive(Clone, PartialEq, Eq)]
pub struct IssuerTransferReceipt {
    pub occurrence_id: u64,
    pub record_id: String,
    pub transfer_id: String,
    pub amount: Q,
    pub issued_at: UtcInstant,
    pub capital_environment: Agreement,
}

/// A custody transfer preserves its asset unit; a conversion changes the asset claim and
/// needs its independently identified operation counterpart. These are economic distinctions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CustodyMovementKind { Transfer, Conversion }

/// The issuer's completed native wallet assessment and original custody arrangement. A
/// staked entitlement is not spendable wallet cash, and this record does not assert a rate.
#[derive(Clone, PartialEq, Eq)]
pub struct CustodyMovement {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub wallet: Agreement,
    pub kind: CustodyMovementKind,
    pub native_type: String,
    pub from: Agreement,
    pub to: Agreement,
    pub assessed_quantity: Q,
    pub effective_at: UtcInstant,
}

/// An original issuer conversion confirmation. Displayed quantities keep their original
/// decimal text; they are not substituted for an unstated exact conversion rate or debit.
#[derive(Clone, PartialEq, Eq)]
pub struct IssuerCustodyConversion {
    pub occurrence_id: u64,
    pub record_id: String,
    pub wallet: Agreement,
    pub native_type: String,
    pub input_asset: exact::name::Asset,
    pub displayed_input: String,
    pub displayed_output: String,
    pub alternate_displayed_output: Option<String>,
    pub issued_at: UtcInstant,
}

/// The individually disclosed quote of a completed retail purchase or sale. These are the
/// operation's contractual terms, not a general fee schedule or the wallet's posted amount.
#[derive(Clone, PartialEq, Eq)]
pub struct QuotedCashTerms {
    pub asset: Asset,
    pub total: Q,
    pub breakdown: Option<QuotedCashBreakdown>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct QuotedCashBreakdown {
    pub subtotal: Q,
    pub fee: Q,
}

impl QuotedCashTerms {
    pub fn agrees_with(&self, other: &Self) -> bool {
        self.asset == other.asset && self.total == other.total
            && match (&self.breakdown, &other.breakdown) {
                (Some(left), Some(right)) => left == right,
                (Some(_), None) | (None, Some(_)) | (None, None) => true,
            }
    }
}

/// An issuer's completed trade confirmation identifies the native asset transaction and its
/// individually disclosed exchange terms. It remains independent of either wallet posting.
#[derive(Clone, PartialEq, Eq)]
pub struct IssuerTradeQuote {
    pub transaction_id: String,
    pub wallet: Agreement,
    pub capital_environment: Agreement,
    pub occurrence_id: u64,
    pub record_id: String,
    pub side: Side,
    pub base_asset: Asset,
    pub quantity: Q,
    pub cash: QuotedCashTerms,
    pub issued_at: UtcInstant,
}

/// Executed retail operation, read from the acquired asset leg and its expanded buy/sell
/// object. The separate quote wallet leg must identify this same operation before compilation.
#[derive(Clone, PartialEq, Eq)]
pub struct QuotedTrade {
    pub operation_id: String,
    pub occurrence_id: u64,
    pub record_id: String,
    pub side: Side,
    pub base_asset: Asset,
    pub quantity: Q,
    pub cash: QuotedCashTerms,
    pub effective_at: UtcInstant,
}

/// Native wallet movement's link to a retail operation. An expanded operation quote remains
/// distinct from the issuer's completed transaction assessment. The latter can establish a
/// historical exchange only with every native member of that operation and source authority.
#[derive(Clone, PartialEq, Eq)]
pub struct WalletTradePosting {
    pub operation_id: String,
    pub wallet: Option<Agreement>,
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub side: Option<Side>,
    pub cash: Option<QuotedCashTerms>,
    pub assessed_quantity: Option<Q>,
    pub effective_at: UtcInstant,
}

/// A native custody account belongs to this exact authenticated inventory and balance cut.
/// The registry and code preserve the issuer's wallet/account identifier, not the desk alias.
#[derive(Clone, PartialEq, Eq)]
pub struct CustodyAccount {
    pub identity: Agreement,
    pub inventory_source: SourceVersion,
    pub source_cut: u64,
    pub source_stamp: crate::Stamp,
    pub sources: Vec<SourceVersion>,
}

/// A keeper's market-position statement. Its last update may be an offsetting execution or
/// an actual settlement. Realized P&L and total spent remain independent reported coordinates;
/// the update clock does not itself assert a cash payment or a contract outcome.
#[derive(Clone, PartialEq, Eq)]
pub struct MarketPositionStatement {
    pub occurrence_id: u64,
    pub record_id: String,
    pub listing: Agreement,
    pub remaining_quantity: Q,
    pub remaining_cost: Q,
    pub total_traded: Q,
    pub realized_pnl: Q,
    pub fees_paid: Q,
    pub updated_at: UtcInstant,
}

/// A native order's independently configured, fee-inclusive quote budget and completed
/// execution statement. This is an aggregate cash law, not an allocation of fees to fills.
#[derive(Clone, PartialEq, Eq)]
pub struct QuoteOrderCommitment {
    pub occurrence_id: u64,
    pub record_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub base_asset: Asset,
    pub quote_asset: Asset,
    pub quote_size: Q,
    pub filled_base: Q,
    pub filled_quote: Q,
    pub total_fees: Q,
    pub total_after_fees: Q,
    pub fill_count: usize,
    pub completed: bool,
    pub effective_at: UtcInstant,
}

/// The source's own execution size and denomination. A quote-sized fill is not converted to
/// an invented base quantity by dividing a rounded reported price.
#[derive(Clone, PartialEq, Eq)]
pub struct QuoteExecution {
    pub occurrence_id: u64,
    pub record_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub price: Q,
    pub quote_size: Q,
    pub effective_at: UtcInstant,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OrderCashLegKind {
    Principal,
    Commission,
    AcquiredAsset,
}

/// Original keeper member of an order occurrence. Wallet rows identify the order but need
/// not identify an individual fill; that distinction survives the aggregate check.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderCashLeg {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub kind: OrderCashLegKind,
}

/// The exact retained frame and native record identifier from which an occurrence was read.
#[derive(Clone, PartialEq, Eq)]
pub struct OccurrenceSource {
    pub source: SourceVersion,
    pub record_id: String,
    pub first_received_cut: u64,
    /// The retained source bytes may precede a later semantic binding or derived posting.
    /// This clock is read from the source index, never supplied by the posting's producer.
    pub source_observed_cut: u64,
}

/// An issuer's actual effective-dated parameter revision. Acquisition may occur later;
/// the stated effective clock and original native record remain independent of that receipt.
#[derive(Clone, PartialEq, Eq)]
pub struct AgreementTermsRevision {
    pub record_id: String,
    pub effective_at: UtcInstant,
    pub params: Vec<Param>,
    pub source: SourceVersion,
}

/// Exact receipt coordinates and immutable source identities used by the account admission
/// boundary. Consumers can pin this alongside a decision and invalidate it on new evidence.
pub struct ConservationEvidence {
    pub origin: String,
    pub account: String,
    pub cash: Vec<CashEvidence>,
    pub position_inventory_cut: Option<u64>,
    pub position_evidence_cut: Option<u64>,
    pub sources: Vec<(SourceVersion, u64)>,
    pub verdict: exact::certificate::Verdict<Q>,
}

pub struct CashEvidence {
    pub asset: exact::name::Asset,
    pub attestation_cut: Option<u64>,
    pub completion: Option<(u64, u64, u64)>,
    pub evidence_cut: u64,
}

#[derive(Clone, PartialEq, Eq)]
pub enum ConservationSubject {
    Account,
    Cash(exact::name::Asset),
    Position(Agreement),
}

/// Facts an acquisition can supply. A refuted arithmetic equality is reported by the exact
/// verdict, not mislabeled as missing evidence or repaired by another opening balance.
#[derive(Clone, PartialEq, Eq)]
pub enum ConservationRequirement {
    KeeperAttestation,
    HistoryScopeDeclaration,
    InceptionCoverage {
        attestation_cut: Option<u64>,
        required_streams: Vec<String>,
    },
    CompletePositionInventory,
    RecordedOccurrence {
        posting_id: String,
    },
    OccurrenceEffectiveTime {
        posting_id: String,
    },
    RetainedOccurrenceSource {
        posting_id: String,
    },
    ApplicablePostingTerm {
        posting_id: String,
        posting_kind: Option<String>,
    },
    RetainedDocument {
        source: SourceVersion,
    },
    ConflictingRecords {
        details: Vec<String>,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct ConservationObligation {
    pub subject: ConservationSubject,
    pub required: ConservationRequirement,
}

impl crate::View {
    /// Enumerate the missing account facts at this evidence cut. Native posting IDs and
    /// independent occurrence kinds distinguish an unacquired transfer or fee law from a
    /// history traversal; none can be discharged by copying the keeper's charged amount.
    pub fn account_conservation_obligations(
        &self,
        origin: &str,
        account: &str,
    ) -> Vec<ConservationObligation> {
        use exact::certificate::{RejectReason, Verdict};
        use ConservationRequirement as Need;
        use ConservationSubject as Subject;
        let mut obligations = Vec::new();
        let mut push = |subject, required| {
            let obligation = ConservationObligation { subject, required };
            if !obligations.contains(&obligation) {
                obligations.push(obligation);
            }
        };
        let spec = self
            .current_utc()
            .and_then(|at| self.cash_history_spec(origin, &at));
        let streams = match spec {
            Some(spec) => spec.required_streams.clone(),
            None => Vec::new(),
        };
        if spec
            .is_none_or(|spec| !spec.supports_genesis_from_api || spec.required_streams.is_empty())
        {
            push(Subject::Account, Need::HistoryScopeDeclaration);
        }
        let mut found_cash = false;
        for ledger in self
            .accounts()
            .values()
            .filter(|ledger| ledger.origin == origin && ledger.account == account)
        {
            found_cash = true;
            let subject = Subject::Cash(ledger.asset.clone());
            if ledger.attested_total_cash.is_none() || ledger.attested_cut.is_none() {
                push(subject.clone(), Need::KeeperAttestation);
            }
            if !ledger.conflicts.is_empty() {
                push(
                    subject.clone(),
                    Need::ConflictingRecords {
                        details: ledger.conflicts.clone(),
                    },
                );
            }
            if matches!(
                ledger.check_inception_cash(),
                Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory
                }
            ) {
                push(
                    subject.clone(),
                    Need::InceptionCoverage {
                        attestation_cut: ledger.attested_cut,
                        required_streams: streams.clone(),
                    },
                );
            }
            if let Some(cut) = ledger.attested_cut {
                match ledger.attestation_sources.get(&cut) {
                    None => push(subject.clone(), Need::KeeperAttestation),
                    Some(source) if !self.has_retained_source(source) => push(
                        subject.clone(),
                        Need::RetainedDocument {
                            source: source.clone(),
                        },
                    ),
                    Some(_) => {}
                }
            }
            if let Some(completion) = ledger
                .active_inception_completion
                .and_then(|id| ledger.inception_completions.get(&id))
            {
                for source in &completion.sources {
                    if !self.has_retained_source(source) {
                        push(
                            subject.clone(),
                            Need::RetainedDocument {
                                source: source.clone(),
                            },
                        );
                    }
                }
            }
            for id in ledger.postings.keys() {
                let inputs = ledger.posting_inputs.get(id);
                let fee_inputs = ledger.fee_posting_inputs.get(id);
                let fee_assessment = ledger.execution_fee_assessments.get(id)
                    .and_then(|assessments| assessments.first()).map(|(assessment, _)| assessment);
                let order_leg = ledger.order_cash_legs.get(id);
                let evidence = ledger.posting_terms.get(id);
                let occurrence_id = inputs
                    .map(|inputs| inputs.occurrence_id)
                    .or_else(|| fee_inputs.map(|inputs| inputs.occurrence_id))
                    .or_else(|| fee_assessment.map(|assessment| assessment.occurrence_id))
                    .or_else(|| order_leg.map(|leg| leg.occurrence_id))
                    .or_else(|| evidence.map(|evidence| evidence.occurrence_id));
                if inputs.is_none() && fee_inputs.is_none() && fee_assessment.is_none() && order_leg.is_none()
                    && occurrence_id.is_none_or(|id| !ledger.occurrences.contains_key(&id))
                {
                    push(
                        subject.clone(),
                        Need::RecordedOccurrence {
                            posting_id: id.clone(),
                        },
                    );
                }
                if inputs.is_some_and(|inputs| inputs.effective_at.is_none()) {
                    push(
                        subject.clone(),
                        Need::OccurrenceEffectiveTime {
                            posting_id: id.clone(),
                        },
                    );
                }
                if occurrence_id.is_none_or(|id| {
                    !ledger.occurrence_sources.get(&id).is_some_and(|sources| {
                        sources.iter().any(|record| {
                            !record.record_id.is_empty() && self.has_retained_source(&record.source)
                        })
                    })
                }) {
                    push(
                        subject.clone(),
                        Need::RetainedOccurrenceSource {
                            posting_id: id.clone(),
                        },
                    );
                }
                let application = evidence.and_then(|evidence| {
                    Some((
                        ledger.occurrences.get(&evidence.occurrence_id)?,
                        ledger.published_posting_terms.get(&evidence.term_id)?,
                    ))
                });
                let law_missing = if order_leg.is_some() {
                    matches!(self.check_order_cash(ledger, id, &ledger.postings[id].amount),
                        Verdict::Rejected { .. })
                } else if fee_inputs.is_some() || ledger.execution_fee_assessments.contains_key(id) {
                    self.check_recorded_fee_assessment(ledger, id, &ledger.postings[id].amount).is_err()
                } else { application.is_none_or(|(occurrence, (term, source))| {
                    !self.has_retained_source(source)
                        || inputs.is_some_and(|inputs| {
                            !self.posting_declaration_matches(
                                origin, inputs, occurrence, term, source,
                            )
                        })
                }) };
                if law_missing {
                    push(
                        subject.clone(),
                        Need::ApplicablePostingTerm {
                            posting_id: id.clone(),
                            posting_kind: inputs.map(|inputs| inputs.kind.clone()),
                        },
                    );
                }
            }
        }
        if !found_cash {
            push(Subject::Account, Need::KeeperAttestation);
        }
        match self.account_positions(origin, account) {
            None => push(Subject::Account, Need::CompletePositionInventory),
            Some(ledger) => {
                if ledger.inventory.is_none() {
                    push(Subject::Account, Need::CompletePositionInventory);
                }
                if ledger.coverage_sources.is_empty()
                    || ledger.covered_inventory_cut != ledger.inventory_cut
                {
                    push(
                        Subject::Account,
                        Need::InceptionCoverage {
                            attestation_cut: ledger.inventory_cut,
                            required_streams: streams,
                        },
                    );
                }
                if !ledger.conflicts.is_empty() {
                    push(
                        Subject::Account,
                        Need::ConflictingRecords {
                            details: ledger.conflicts.clone(),
                        },
                    );
                }
                for source in &ledger.coverage_sources {
                    if !self.has_retained_source(source) {
                        push(
                            Subject::Account,
                            Need::RetainedDocument {
                                source: source.clone(),
                            },
                        );
                    }
                }
                for (key, position) in &ledger.positions {
                    let subject = Subject::Position(position.listing.clone());
                    if position.attestation.is_none()
                        && ledger
                            .inventory
                            .as_ref()
                            .is_none_or(|inventory| inventory.contains_key(key))
                    {
                        push(subject.clone(), Need::KeeperAttestation);
                    }
                    for id in position.postings.keys() {
                        let inputs = ledger.posting_inputs.get(id);
                        let evidence = ledger.posting_terms.get(&(key.clone(), id.clone()));
                        let occurrence_id = inputs
                            .map(|inputs| inputs.occurrence_id)
                            .or_else(|| evidence.map(|evidence| evidence.occurrence_id));
                        if inputs.is_none()
                            && occurrence_id.is_none_or(|id| !ledger.occurrences.contains_key(&id))
                        {
                            push(
                                subject.clone(),
                                Need::RecordedOccurrence {
                                    posting_id: id.clone(),
                                },
                            );
                        }
                        if inputs.is_some_and(|inputs| inputs.effective_at.is_none()) {
                            push(
                                subject.clone(),
                                Need::OccurrenceEffectiveTime {
                                    posting_id: id.clone(),
                                },
                            );
                        }
                        if occurrence_id.is_none_or(|id| {
                            !ledger.occurrence_sources.get(&id).is_some_and(|sources| {
                                sources.iter().any(|record| {
                                    !record.record_id.is_empty()
                                        && self.has_retained_source(&record.source)
                                })
                            })
                        }) {
                            push(
                                subject.clone(),
                                Need::RetainedOccurrenceSource {
                                    posting_id: id.clone(),
                                },
                            );
                        }
                        let application = evidence.and_then(|evidence| {
                            Some((
                                ledger.occurrences.get(&evidence.occurrence_id)?,
                                ledger.published_posting_terms.get(&evidence.term_id)?,
                            ))
                        });
                        if application.is_none_or(|(occurrence, (term, source))| {
                            !self.has_retained_source(source)
                                || inputs.is_some_and(|inputs| {
                                    !self.posting_declaration_matches(
                                        origin, inputs, occurrence, term, source,
                                    )
                                })
                        }) {
                            push(
                                subject.clone(),
                                Need::ApplicablePostingTerm {
                                    posting_id: id.clone(),
                                    posting_kind: inputs.map(|inputs| inputs.kind.clone()),
                                },
                            );
                        }
                    }
                }
            }
        }
        obligations
    }

    /// Resolve the independently declared law at the occurrence's actual effective time. A
    /// newly observed equally specific law makes the selection ambiguous immediately.
    pub fn posting_formula(
        &self,
        origin: &str,
        posting: &PostingInputs,
    ) -> Result<Option<&crate::VenueTermRecord>, &'static str> {
        use crate::terms::{build_term_context, select_venue_term};
        let at = posting.effective_at.as_ref().ok_or("native posting has no effective time")?;
        let listing = self.listing(&posting.listing);
        let code = String::from_utf8_lossy(posting.listing.id().code());
        let context = build_term_context(&code, listing.as_ref(), &[]);
        let selected = select_venue_term(
            self.venue_terms().values(), origin, None, &context, at,
            |rule| {
                if let crate::VenueTermRule::PostingFormula(formula) = rule {
                    if formula.posting_kind == posting.kind { Some(formula) } else { None }
                } else {
                    None
                }
            },
        )?;
        Ok(selected.map(|(record, _)| record))
    }

    /// Bind native inputs to one applicable, retained source declaration. Both acquisition and
    /// later statement checks use this same binding; exact owns expression evaluation.
    pub fn bind_posting_inputs(
        &self,
        origin: &str,
        posting: &PostingInputs,
    ) -> Option<(exact::conservation::Occurrence, exact::conservation::PostingTerm, SourceVersion)> {
        let declaration = match self.posting_formula(origin, posting) {
            Ok(Some(declaration)) => declaration,
            Ok(None) | Err(_) => return None,
        };
        let crate::VenueTermRule::PostingFormula(formula) = &declaration.rule else {
            return None;
        };
        let source = self.retained_governing_source(declaration)?;
        let mut inputs = Vec::new();
        for name in &formula.inputs {
            let mut matching = posting.inputs.iter().filter(|(field, _)| field == name);
            inputs.push(matching.next()?.1.clone());
            if matching.next().is_some() { return None; }
        }
        if inputs.len() != posting.inputs.len() { return None; }
        let digest = String::from_utf8(source.digest.lower_hex()).expect("hex is UTF-8");
        let term_id = evidence_identity(&["posting-term", origin, &declaration.id, &digest]);
        Some((
            exact::conservation::Occurrence { id: posting.occurrence_id, inputs },
            exact::conservation::PostingTerm { id: term_id, input_count: formula.inputs.len(),
                expression: formula.expression.clone() },
            source,
        ))
    }

    /// Every cited digest and quoted passage must have retained bytes. A source identifier or
    /// a digest-only observation does not establish what the publisher said.
    pub fn retained_governing_source(
        &self,
        declaration: &crate::VenueTermRecord,
    ) -> Option<SourceVersion> {
        let mut first = None;
        if declaration.provenance.is_empty() {
            return None;
        }
        for citation in &declaration.provenance {
            if citation.doc_key.is_empty() {
                return None;
            }
            let source = Source::of(exact::name::Scoped::of(
                b"governing-document",
                citation.doc_key.as_bytes(),
            ));
            // A historical posting can cite an earlier revision of its named publisher
            // document. Identical bytes under an unrelated source never supply that identity.
            let version = self
                .source_lineage(&source)?
                .revisions
                .iter()
                .find_map(|revision| {
                    if revision.version.digest != citation.sha256 {
                        return None;
                    }
                    let body = revision.body.as_ref()?;
                    // Literal citation anchors are byte identities, not semantic phrase rules.
                    if citation.from.is_empty() || citation.through.is_empty() {
                        return None;
                    }
                    let bytes = body.bytes();
                    if bytes.get(..5) == Some(b"%PDF-") {
                        return self.source_text(&revision.version)
                            .filter(|text| text.contains_citation(&citation.from, &citation.through))
                            .map(|_| revision.version.clone());
                    }
                    if std::str::from_utf8(bytes).is_err() {
                        return None;
                    }
                    let start = bytes
                        .windows(citation.from.len())
                        .position(|w| w == citation.from.as_bytes())?;
                    bytes[start..]
                        .windows(citation.through.len())
                        .position(|w| w == citation.through.as_bytes())?;
                    Some(revision.version.clone())
                })?;
            if first.is_none() {
                first = Some(version);
            }
        }
        first
    }

    /// Recheck a compiled application against the current source set. Compilation may have
    /// occurred earlier; later conflicting or more specific law cannot leave stale admission.
    pub fn posting_declaration_matches(
        &self,
        origin: &str,
        posting: &PostingInputs,
        occurrence: &exact::conservation::Occurrence,
        term: &exact::conservation::PostingTerm,
        source: &SourceVersion,
    ) -> bool {
        let Ok(Some(declaration)) = self.posting_formula(origin, posting) else {
            return false;
        };
        let crate::VenueTermRule::PostingFormula(formula) = &declaration.rule else {
            return false;
        };
        let Some(current_source) = self.retained_governing_source(declaration) else {
            return false;
        };
        let digest = String::from_utf8(current_source.digest.lower_hex()).expect("hex is UTF-8");
        if current_source != *source
            || term.id != evidence_identity(&["posting-term", origin, &declaration.id, &digest])
            || term.input_count != formula.inputs.len()
            || term.expression != formula.expression
            || occurrence.id != posting.occurrence_id
            || occurrence.inputs.len() != formula.inputs.len()
            || posting.inputs.len() != formula.inputs.len()
        {
            return false;
        }
        for (name, value) in formula.inputs.iter().zip(&occurrence.inputs) {
            let mut matching = posting.inputs.iter().filter(|(field, _)| field == name);
            if matching.next().is_none_or(|(_, input)| input != value) || matching.next().is_some()
            {
                return false;
            }
        }
        true
    }
}
