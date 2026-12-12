//! Content-addressed governing documents retained alongside their source identity.

use exact::instant::UtcInstant;
use exact::name::Agreement;
use exact::name::Source;
use exact::num::Q;
use exact::schema::{Digest, SourceVersion};
use sha2::{Digest as _, Sha256};

/// A source version whose digest was computed from its retained bytes.
///
/// The private fields prevent a digest-only observation from being used as retained evidence.
/// This binds bytes to a version; applicability and the interpretation of those bytes remain
/// properties of the governing term and its occurrence-bound compilation.
#[derive(Clone, PartialEq, Eq)]
pub struct RetainedSourceDocument {
    version: SourceVersion,
    bytes: Vec<u8>,
}

impl RetainedSourceDocument {
    pub fn from_bytes(source: Source, bytes: Vec<u8>) -> Self {
        let digest = sha256_digest(&bytes);
        Self {
            version: SourceVersion { source, digest },
            bytes,
        }
    }

    /// Represent this retained version through the canonical issuer revision event (strictly for
    /// public governing documents).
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
            body: Some(self.bytes),
            body_len: Some(body_len),
            body_stored: false,
        }
    }

    /// Represent this retained raw account/history frame through the private account-evidence
    /// event so it enters `View::account_evidence_lineages()` for conservation without ever
    /// leaking into public `View::source_lineages()`, `reading::Corpus`, or `rust/latent`.
    pub fn into_account_event(
        self,
        origin: impl Into<String>,
        account: impl Into<String>,
    ) -> crate::event::Event {
        let body_len = u64::try_from(self.bytes.len()).expect("retained body length fits u64");
        crate::event::Event::AccountSourceServed {
            origin: origin.into(),
            account: account.into(),
            source: self.version.source,
            digest: self.version.digest,
            body: Some(self.bytes),
            body_len: Some(body_len),
        }
    }

    pub fn version(&self) -> &SourceVersion {
        &self.version
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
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

/// The exact retained frame and native record identifier from which an occurrence was read.
#[derive(Clone, PartialEq, Eq)]
pub struct OccurrenceSource {
    pub source: SourceVersion,
    pub record_id: String,
    pub first_received_cut: u64,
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
                let evidence = ledger.posting_terms.get(id);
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
    ) -> Option<&crate::VenueTermRecord> {
        use crate::terms::{build_term_context, is_term_active_at, scope_specificity};
        let at = posting.effective_at.as_ref()?;
        let listing = self.listing(&posting.listing);
        let code = String::from_utf8_lossy(posting.listing.id().code());
        let context = build_term_context(&code, listing.as_ref(), &[]);
        let mut candidates = Vec::new();
        for ((term_origin, _), declaration) in self.venue_terms() {
            if term_origin != origin || !is_term_active_at(declaration, at) {
                continue;
            }
            let crate::VenueTermRule::PostingFormula(formula) = &declaration.rule else {
                continue;
            };
            if formula.posting_kind != posting.kind {
                continue;
            }
            let Some(specificity) = scope_specificity(&declaration.scope, None, &context) else {
                continue;
            };
            candidates.push((specificity, declaration));
        }
        let max = candidates.iter().map(|(score, _)| *score).max()?;
        candidates.retain(|(score, _)| *score == max);
        (candidates.len() == 1).then(|| candidates[0].1)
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
        let Some(declaration) = self.posting_formula(origin, posting) else {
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
