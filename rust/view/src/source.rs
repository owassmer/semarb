//! Content-addressed governing documents retained alongside their source identity.

use exact::instant::UtcInstant;
use exact::name::Agreement;
use exact::name::Source;
use exact::num::Q;
use exact::schema::{Digest, SourceVersion};
use sha2::{Digest as _, Sha256};
use std::sync::Arc;

/// A source version whose digest was computed from its retained bytes.
///
/// The private fields prevent a digest-only observation from being used as retained evidence.
/// This binds bytes to a version; applicability and the interpretation of those bytes remain
/// properties of the governing term and its occurrence-bound compilation.
///
/// The bytes are held in the state, or, for a body the tape's blob store holds, by the digest
/// they were checked against when the state took them ([`Self::stored_from`]): the blob store
/// keeps them, and a reader reads them there ([`Self::bytes`]).
#[derive(Clone, PartialEq, Eq)]
pub struct RetainedSourceDocument {
    version: SourceVersion,
    held: Held,
}

/// Where a retained document's checked bytes are.
#[derive(Clone, PartialEq, Eq)]
enum Held {
    /// In the state: a body made from a frame's own bytes. A document never changes, so every
    /// copy of the state, and every compile input that cites it, shares the one allocation.
    Bytes(Arc<[u8]>),
    /// In the tape's blob store under the version's digest, `len` bytes long, checked against
    /// both when the state took them.
    Stored { len: u64 },
}

/// A blob read: the bytes a tape's blob store holds under a SHA-256 (its 32 bytes), as a reader
/// of a stored body is given it by whoever holds the blob store.
pub type BlobRead<'r> = &'r dyn Fn(&[u8; 32]) -> Result<Vec<u8>, String>;

impl RetainedSourceDocument {
    pub fn from_bytes(source: Source, bytes: Vec<u8>) -> Self {
        let digest = sha256_digest(&bytes);
        Self {
            version: SourceVersion { source, digest },
            held: Held::Bytes(Arc::from(bytes)),
        }
    }

    /// The document of `bytes`, a body the tape's blob store holds: its digest is computed from
    /// the bytes, as [`Self::from_bytes`] computes it, and only their length is kept.
    pub fn stored_from(source: Source, bytes: &[u8]) -> Self {
        let digest = sha256_digest(bytes);
        let len = u64::try_from(bytes.len()).expect("retained body length fits u64");
        Self {
            version: SourceVersion { source, digest },
            held: Held::Stored { len },
        }
    }

    /// Whether the bytes are held in the blob store rather than in the state.
    pub fn is_stored(&self) -> bool {
        matches!(self.held, Held::Stored { .. })
    }

    /// Represent this retained version through the canonical issuer revision event (strictly for
    /// public governing documents): with its bytes, or as the header of a stored body.
    pub fn into_event(self) -> crate::event::Event {
        let (body, body_len, body_stored) = self.held.into_body();
        crate::event::Event::SourceServed {
            source: self.version.source,
            digest: self.version.digest,
            version_tag: None,
            published_at: None,
            effective_at: None,
            supersedes: None,
            content_type: None,
            body,
            body_len: Some(body_len),
            body_stored,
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
        let (body, body_len, body_stored) = self.held.into_body();
        crate::event::Event::AccountSourceServed {
            origin: origin.into(),
            account: account.into(),
            source: self.version.source,
            digest: self.version.digest,
            body,
            body_len: Some(body_len),
            body_stored,
        }
    }

    /// Represent this retained raw account/history frame through `AccountSourceServed` with
    /// `body_stored: true`, so `View` verifies SHA-256 and exact byte length from `body` at fold
    /// time and retains only the verified digest and length (`Held::Stored`) in RAM/checkpoints.
    pub fn into_stored_account_event(
        self,
        origin: impl Into<String>,
        account: impl Into<String>,
    ) -> crate::event::Event {
        let (body, body_len, _) = self.held.into_body();
        crate::event::Event::AccountSourceServed {
            origin: origin.into(),
            account: account.into(),
            source: self.version.source,
            digest: self.version.digest,
            body,
            body_len: Some(body_len),
            body_stored: true,
        }
    }

    pub fn version(&self) -> &SourceVersion {
        &self.version
    }

    /// The document's bytes: those the state holds, or those `load` reads from the tape's blob
    /// store under the digest, which must hash to it and be the length checked when the state
    /// took them. A stored body with no blob read given, or one whose read fails either test, is
    /// refused by name, never read as empty.
    pub fn bytes(&self, load: Option<BlobRead<'_>>) -> Result<std::borrow::Cow<'_, [u8]>, String> {
        let len = match &self.held {
            Held::Bytes(bytes) => return Ok(std::borrow::Cow::Borrowed(&bytes[..])),
            Held::Stored { len } => *len,
        };
        let address = <[u8; 32]>::try_from(self.version.digest.bytes())
            .map_err(|_| format!("stored body of {}: its digest is not 32 bytes", named(&self.version.source)))?;
        let Some(load) = load else {
            return Err(format!(
                "stored body of {} at {}: no blob read was given to read it",
                named(&self.version.source),
                hex(&address)
            ));
        };
        let bytes = load(&address).map_err(|why| format!("stored body at {}: {why}", hex(&address)))?;
        if !matches!(u64::try_from(bytes.len()), Ok(read) if read == len) {
            return Err(format!("stored body at {}: {} bytes where {len} are recorded", hex(&address), bytes.len()));
        }
        if sha256_digest(&bytes) != self.version.digest {
            return Err(format!("stored body at {}: its bytes are not its digest's", hex(&address)));
        }
        Ok(std::borrow::Cow::Owned(bytes))
    }
}

impl Held {
    /// The body an event states for these bytes: the bytes, their length, and whether the blob
    /// store holds them.
    fn into_body(self) -> (Option<Vec<u8>>, u64, bool) {
        match self {
            Held::Bytes(bytes) => {
                let len = u64::try_from(bytes.len()).expect("retained body length fits u64");
                (Some(bytes.to_vec()), len, false)
            }
            Held::Stored { len } => (None, len, true),
        }
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A source as a refusal names it: its registry and code.
fn named(source: &Source) -> String {
    format!(
        "{} {}",
        String::from_utf8_lossy(source.id().registry()),
        String::from_utf8_lossy(source.id().code())
    )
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

/// Native inputs to an order-dependent fee. The execution and keeper posting remain separate;
/// the charged amount is read from the cash ledger. The native cumulative fields establish
/// which earlier executions are required, independently of page order or receipt cut.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderFeeInputs {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub order_id: String,
    pub listing: Agreement,
    /// Whether the fill took or made liquidity, as the venue states it; none where it states
    /// neither (Coinbase's UNKNOWN_LIQUIDITY_INDICATOR), and then every role the declarations
    /// admit is a candidate the stated fee decides among.
    pub role: Option<crate::TermRole>,
    pub context: Vec<(String, String)>,
    pub quantity: Q,
    /// The price of the contract's YES side at the fill, which a quadratic fee formula reads.
    pub yes_price: Q,
    /// The price per unit paid or received on the side the fill traded, as the venue states it:
    /// the fill's own price, which its principal posting multiplies by the quantity, and the
    /// outlay a per-trade rounding or fee accumulator rounds.
    pub outlay_price: Q,
    pub cumulative_quantity: Option<Q>,
    pub cumulative_fee: Option<Q>,
    pub effective_at: Option<UtcInstant>,
}

impl OrderFeeInputs {
    /// The desk's request and the venue's acknowledgement prove the entry
    /// channel. Both schedule resolution and the cumulative prefix checker
    /// must see that same evidence. A manual indicator cannot supply it.
    fn fee_tags(
        &self,
        entry: Option<&[SourceVersion; 2]>,
    ) -> Result<Vec<(String, String)>, exact::certificate::RejectReason> {
        use exact::certificate::RejectReason;
        let mut names = std::collections::BTreeSet::new();
        for (name, value) in &self.context {
            if name == "listing_code"
                || !names.insert(name.as_str())
                || (entry.is_some() && name == "order_entry" && value != "api")
            {
                return Err(RejectReason::AccountConflict);
            }
        }
        let mut tags = self.context.clone();
        if entry.is_some() && !names.contains("order_entry") {
            tags.push(("order_entry".into(), "api".into()));
        }
        Ok(tags)
    }
}


/// Inspectable application of an order fee law to retained native executions. This is a
/// numerical witness at the current view, not an admission token: account admission rebuilds
/// it so later records or competing governing terms cannot leave a stale fee acceptance.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderFeeApplication {
    pub order_id: String,
    pub posting_ids: Vec<String>,
    pub record_ids: Vec<String>,
    pub posting: exact::conservation::TermPosting,
    pub prefix: Vec<exact::conservation::OrderFeeOccurrence>,
    pub term: exact::conservation::CumulativeFeeTerm,
    pub sources: Vec<SourceVersion>,
    /// Conditions of the published declaration not established by the native occurrence.
    /// A numerical comparison under these conditions remains conditional and cannot admit cash.
    pub unresolved_scope: Vec<crate::TermCondition>,
    empirical_buy_per_price_level: bool,
    buy: bool,
}

struct FeeDeclaration {
    term: exact::conservation::CumulativeFeeTerm,
    sources: Vec<SourceVersion>,
    unresolved: Vec<crate::TermCondition>,
    empirical_buy_per_price_level: bool,
}

impl OrderFeeApplication {
    /// Compare the declared empirical accumulation model with every original
    /// charge in the prefix. This diagnostic has no authority over admission.
    pub fn empirical_prefix_agrees(&self) -> Option<bool> {
        if !self.empirical_buy_per_price_level || self.prefix.is_empty() {
            return None;
        }
        let fills: Vec<_> = self.prefix.iter().map(|o| o.fill.clone()).collect();
        match exact::fees::eval_cumulative_cap_order_fees(
            &self.term.rate,
            self.term.rounding,
            &self.term.quantum,
            self.buy,
            &fills,
            &self.term.full_payout,
        ) {
            exact::opt::Opt::Some { value } => Some(
                value.len() == self.prefix.len()
                    && value.iter().zip(&self.prefix).all(|(fee, o)| fee.neg() == o.amount),
            ),
            exact::opt::Opt::None => None,
        }
    }

    pub fn check(&self) -> exact::certificate::Verdict<Q> {
        if !self.unresolved_scope.is_empty() {
            return exact::certificate::Verdict::Rejected {
                reason: exact::certificate::RejectReason::PostingTermMissing,
            };
        }
        self.check_amount()
    }

    /// Numerical comparison under this declaration's explicit scope. Callers must display
    /// `unresolved_scope` with this result; only `check()` can discharge the fee application.
    /// The declaration states that this order's fills accumulate per price level before
    /// rounding (an order of the side the declaration names), not the literal per-fill cap.
    pub fn accumulates_per_price_level(&self) -> bool {
        self.empirical_buy_per_price_level && self.buy
    }

    pub fn check_amount(&self) -> exact::certificate::Verdict<Q> {
        // The declaration's fold, as it states it: an order whose fills the venue is stated to
        // accumulate per price level (buys, where the declaration says so) is checked that way,
        // every other order by the literal per-fill cap.
        if self.accumulates_per_price_level() {
            exact::conservation::check_cumulative_fee_posting_per_price(
                &self.posting,
                &self.prefix,
                &self.term,
            )
        } else {
            exact::conservation::check_cumulative_fee_posting(&self.posting, &self.prefix, &self.term)
        }
    }
}

/// The exact retained frame and native record identifier from which an occurrence was read.
#[derive(Clone, PartialEq, Eq)]
pub struct OccurrenceSource {
    pub source: SourceVersion,
    pub record_id: String,
    pub first_received_cut: u64,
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
    /// No word names the origin as acting: the desk holds no custody of its accounts.
    Custody,
    /// No statement received since custody began places every posting received so far, so the
    /// account has no opening yet (ACCEPTANCE B2).
    Opening {
        custody_start: u64,
    },
    /// A statement received since the opening is not the opening plus the postings since.
    UnexplainedChange {
        opening: u64,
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
    OrderFeePrefix {
        posting_id: String,
        order_id: String,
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
    /// A fee posting on an order the desk sent, held to the fee its declared terms state for the
    /// fill (ACCEPTANCE B2: each posting explained by the term that governs it). The terms are
    /// the ones the desk prices its orders by ([`View::resolve_venue_terms`]) at the fill's
    /// instant: the schedule of the role the venue states, or, where it states none, of any role
    /// whose fee equals the stated one. A per-fill fold charges each fill alone. A fee
    /// accumulator folds the order's fills in the order the venue sent them, once every fill the
    /// order states it has had is here; where two of them arrived in one reply, nothing states
    /// their order, so the order's total is held and the split stays pending. The cumulative cap
    /// is the order fee application's ([`OrderFeeApplication::check`]).
    pub fn desk_order_fee(
        &self,
        ledger: &crate::AccountLedger,
        id: &str,
        amount: &Q,
    ) -> exact::certificate::Verdict<Q> {
        use crate::OrderFeeFoldSpec;
        use exact::certificate::{RejectReason, Verdict};
        use exact::conservation::{compare_amounts, Coordinate};
        let missing = || Verdict::Rejected {
            reason: RejectReason::PostingTermMissing,
        };
        let pending = || Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
        let Some(inputs) = ledger.order_fee_inputs.get(id) else {
            return missing();
        };
        let Ok(terms) = self.desk_fee_terms(ledger, inputs) else {
            return missing();
        };
        let schedules = terms.role_schedules(inputs.role);
        if schedules.is_empty() {
            return missing();
        }
        match &terms.order_fold {
            OrderFeeFoldSpec::CumulativeCap { .. } => {
                match self.order_fee_application(&ledger.origin, &ledger.account, &ledger.asset, id)
                {
                    Ok(application) => application.check(),
                    Err(reason) => Verdict::Rejected { reason },
                }
            }
            OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted => {
                let mut verdict = missing();
                for (schedule, _) in schedules {
                    let price = schedule_price(schedule, inputs);
                    let exact::opt::Opt::Some { value: fee } =
                        terms.fill_fee(schedule, &inputs.quantity, price)
                    else {
                        continue;
                    };
                    verdict = compare_amounts(Coordinate::Cash, &fee.neg(), amount);
                    if matches!(verdict, Verdict::Established { .. }) {
                        return verdict;
                    }
                }
                verdict
            }
            OrderFeeFoldSpec::FeeAccumulator => {
                // The order's fills, in the order their fee postings arrived.
                let mut fills: Vec<(&OrderFeeInputs, u64, &Q)> = ledger
                    .order_fee_inputs
                    .values()
                    .filter(|fill| fill.order_id == inputs.order_id)
                    .filter_map(|fill| {
                        let posting = ledger.postings.get(&fill.posting_id)?;
                        Some((fill, posting.cut, &posting.amount))
                    })
                    .collect();
                fills.sort_by_key(|(_, cut, _)| *cut);
                // Every fill the order states it has had must be here: a fill's charge depends on
                // the ones before it.
                let Some(stated) = ledger
                    .orders
                    .get(&inputs.order_id)
                    .and_then(|order| order.filled.as_ref())
                else {
                    return pending();
                };
                let mut held = Q::zero();
                for (fill, _, _) in &fills {
                    held = held.add(&fill.quantity);
                }
                if held != *stated {
                    return pending();
                }
                let Some(full_payout) = terms.full_payout.as_ref() else {
                    return missing();
                };
                let tied = fills.iter().zip(fills.iter().skip(1)).any(|(a, b)| a.1 == b.1);
                let position = fills
                    .iter()
                    .position(|(fill, _, _)| fill.posting_id == inputs.posting_id);
                let terms_of: Vec<exact::fees::FillTerm> = fills
                    .iter()
                    .map(|(fill, _, _)| exact::fees::FillTerm {
                        qty: fill.quantity.clone(),
                        yes_price: fill.yes_price.clone(),
                        outlay_price: fill.outlay_price.clone(),
                    })
                    .collect();
                let zero = Q::zero();
                let mut verdict = missing();
                for (schedule, trade_rounding) in schedules {
                    let (rate, rounding, quantum, balance_precision) = match schedule {
                        exact::fees::FeeSchedule::QuadraticAccumulator {
                            rate,
                            balance_precision,
                            ..
                        } => {
                            let Some((rounding, quantum)) = trade_rounding else {
                                continue;
                            };
                            (rate, *rounding, quantum, balance_precision)
                        }
                        exact::fees::FeeSchedule::Zero => (
                            &zero,
                            exact::amount::Rounding::Up,
                            &terms.balance_grid,
                            &terms.balance_grid,
                        ),
                        exact::fees::FeeSchedule::PerContract { .. }
                        | exact::fees::FeeSchedule::Notional { .. }
                        | exact::fees::FeeSchedule::Quadratic { .. }
                        | exact::fees::FeeSchedule::QuadraticCumulative { .. }
                        | exact::fees::FeeSchedule::FlatTicket { .. }
                        | exact::fees::FeeSchedule::MinTicketPerContract { .. }
                        | exact::fees::FeeSchedule::MinTicketNotional { .. }
                        | exact::fees::FeeSchedule::TieredNotional { .. }
                        | exact::fees::FeeSchedule::CarryFinancing { .. }
                        | exact::fees::FeeSchedule::Composite { .. } => continue,
                    };
                    let exact::opt::Opt::Some { value: charges } =
                        exact::fees::eval_accumulator_order_fees(
                            rate,
                            rounding,
                            quantum,
                            balance_precision,
                            &terms_of,
                            full_payout,
                        )
                    else {
                        continue;
                    };
                    verdict = if tied {
                        let mut charged = Q::zero();
                        let mut posted = Q::zero();
                        for (charge, (_, _, amount)) in charges.iter().zip(&fills) {
                            charged = charged.add(charge);
                            posted = posted.add(amount);
                        }
                        match compare_amounts(Coordinate::Cash, &charged.neg(), &posted) {
                            Verdict::Established { .. } => Verdict::Established {
                                checked: amount.clone(),
                            },
                            Verdict::Refuted { .. } | Verdict::Rejected { .. } => pending(),
                        }
                    } else {
                        match position.and_then(|index| charges.get(index)) {
                            Some(charge) => compare_amounts(Coordinate::Cash, &charge.neg(), amount),
                            None => missing(),
                        }
                    };
                    if matches!(verdict, Verdict::Established { .. }) {
                        return verdict;
                    }
                }
                verdict
            }
        }
    }

    /// The posting key a fee on an order the desk sent applies its term under: the fill's
    /// occurrence, and the identity of the terms the fee was evaluated by.
    pub(crate) fn desk_fee_key(
        &self,
        ledger: &crate::AccountLedger,
        id: &str,
    ) -> Result<exact::conservation::PostingKey, exact::certificate::RejectReason> {
        use exact::certificate::RejectReason;
        let inputs = ledger
            .order_fee_inputs
            .get(id)
            .ok_or(RejectReason::PostingTermMissing)?;
        let terms = self.desk_fee_terms(ledger, inputs)?;
        if matches!(terms.order_fold, crate::OrderFeeFoldSpec::CumulativeCap { .. }) {
            let application =
                self.order_fee_application(&ledger.origin, &ledger.account, &ledger.asset, id)?;
            return Ok(exact::conservation::PostingKey {
                occurrence_id: application.posting.occurrence_id,
                term_id: application.posting.term_id,
            });
        }
        let mut parts = vec!["desk-order-fee", ledger.origin.as_str()];
        parts.extend(terms.term_ids_used.iter().map(String::as_str));
        Ok(exact::conservation::PostingKey {
            occurrence_id: inputs.occurrence_id,
            term_id: evidence_identity(&parts),
        })
    }

    /// The venue terms a fill of the desk's is charged by: those of its listing, at its instant,
    /// with the fill's own tags.
    fn desk_fee_terms(
        &self,
        ledger: &crate::AccountLedger,
        inputs: &OrderFeeInputs,
    ) -> Result<crate::ResolvedVenueTerms, exact::certificate::RejectReason> {
        use exact::certificate::RejectReason;
        let Ok(code) = std::str::from_utf8(inputs.listing.id().code()) else {
            return Err(RejectReason::PostingTermMissing);
        };
        let at = inputs
            .effective_at
            .as_ref()
            .ok_or(RejectReason::PostingTermMissing)?;
        let entry = self.api_entry(&ledger.origin, &ledger.account, inputs)?;
        let tags = inputs.fee_tags(entry)?;
        // A listing or term the terms need and the view lacks is, for this posting, a term not
        // there to hold it to.
        let Ok(mut terms) =
            self.resolve_venue_terms(&ledger.origin, &ledger.account, code, None, &tags, at)
        else {
            return Err(RejectReason::PostingTermMissing);
        };
        if let Some(role) = inputs.role {
            terms.term_ids_used = terms
                .reachable_term_ids(role == crate::TermRole::Taker, role == crate::TermRole::Maker)
                .map_err(|_| RejectReason::PostingTermMissing)?;
        }
        // A fee is held to a term only while the publisher's bytes it cites are retained, as a
        // posting formula is ([`Self::retained_governing_sources`]): the formula, the order's
        // fold and any rebate the fill is charged by.
        for id in &terms.term_ids_used {
            let Some(term) = self.venue_terms().get(&(ledger.origin.clone(), id.clone())) else {
                return Err(RejectReason::PostingTermMissing);
            };
            let charges = match &term.rule {
                crate::VenueTermRule::FeeFormula(_)
                | crate::VenueTermRule::OrderFeeFold(_)
                | crate::VenueTermRule::Rebate(_) => true,
                crate::VenueTermRule::PostingFormula(_)
                | crate::VenueTermRule::BalancePrecision { .. }
                | crate::VenueTermRule::LeastFill { .. }
                | crate::VenueTermRule::PriceTick { .. }
                | crate::VenueTermRule::TradingClose { .. }
                | crate::VenueTermRule::ContractSpec(_)
                | crate::VenueTermRule::OrderEndpoints(_)
                | crate::VenueTermRule::RateQuota(_)
                | crate::VenueTermRule::SharedBookMirror(_)
                | crate::VenueTermRule::CashHistoryStreams(_)
                | crate::VenueTermRule::FeedManifest(_)
                | crate::VenueTermRule::CapitalEnvironment(_)
                | crate::VenueTermRule::TransferEndpoint(_)
                | crate::VenueTermRule::ConversionEndpoint(_)
                | crate::VenueTermRule::RestingReward(_) => false,
            };
            if charges && self.retained_governing_sources(term).is_none() {
                return Err(RejectReason::PostingTermMissing);
            }
        }
        Ok(terms)
    }


    /// Price the retained fill under a specified role. An exact amount
    /// match cannot establish that role, the historical tier, or the
    /// independence of a schedule calibrated on the same statement.
    pub fn fill_fee_comparison(
        &self,
        ledger: &crate::AccountLedger,
        id: &str,
        role: crate::TermRole,
    ) -> Option<exact::certificate::Verdict<Q>> {
        use crate::terms::{build_term_context, is_term_active_at, scope_specificity};
        use crate::{FeeFormulaSpec, OrderFeeFoldSpec, RateSource, TermRole, VenueTermRule};
        use exact::conservation::{compare_amounts, Coordinate};

        let input = ledger.posting_inputs.get(id)?;
        let fill = ledger.fills.get(&input.record_id)?;
        let post = ledger.postings.get(id)?;
        if input.order_id.as_ref() != Some(&fill.order_id)
            || input.listing != fill.listing
            || post.kind != "commission"
            || input.effective_at != post.effective_at
            || !matches!(
                (input.kind.as_str(), role),
                ("execution_fee", _)
                    | ("execution_taker_fee", TermRole::Taker)
                    | ("execution_maker_fee", TermRole::Maker)
            )
            || !ledger
                .occurrence_sources
                .get(&input.occurrence_id)?
                .iter()
                .any(|r| {
                    r.record_id == input.record_id
                        && self.retained_account_evidence(&r.source).is_some()
                })
        {
            return None;
        }
        let at = input.effective_at.as_ref()?;
        let code = String::from_utf8_lossy(input.listing.id().code());
        let context = build_term_context(&code, None, &[]);
        let select = |role, accepts: fn(&VenueTermRule) -> bool| {
            let mut terms = self
                .structural_venue_terms_for(&ledger.origin)
                .filter_map(|term| {
                    if !is_term_active_at(term, at) || !accepts(&term.rule) {
                        return None;
                    }
                    Some((scope_specificity(&term.scope, role, &context)?, term))
                })
                .collect::<Vec<_>>();
            let n = terms.iter().map(|(n, _)| *n).max()?;
            terms.retain(|(score, _)| *score == n);
            if terms.len() != 1 {
                return None;
            }
            self.retained_governing_sources(terms[0].1)?;
            Some(&terms[0].1.rule)
        };
        let VenueTermRule::OrderFeeFold(
            OrderFeeFoldSpec::PerFill | OrderFeeFoldSpec::PerFillNetted,
        ) = select(None, |t| matches!(t, VenueTermRule::OrderFeeFold(_)))?
        else {
            return None;
        };
        let VenueTermRule::FeeFormula(FeeFormulaSpec::Notional {
            rate: RateSource::Const(rate),
            rounding,
            quantum,
        }) = select(Some(role), |t| matches!(t, VenueTermRule::FeeFormula(_)))?
        else {
            return None;
        };
        let schedule = exact::fees::FeeSchedule::Notional {
            rate: rate.clone(),
            rounding: *rounding,
            quantum: quantum.clone(),
        };
        let exact::opt::Opt::Some { value } =
            exact::fees::fill_fee(&schedule, &fill.qty, &fill.price, &Q::one())
        else {
            return None;
        };
        Some(compare_amounts(
            Coordinate::Cash,
            &value.neg(),
            &post.amount,
        ))
    }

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
        let custody = self.custody_start(origin).map(|(cut, _)| cut);
        if custody.is_none() {
            push(Subject::Account, Need::Custody);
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
            let opening = self.opening(ledger);
            match (custody, opening) {
                (Some(custody_start), None) => {
                    push(subject.clone(), Need::Opening { custody_start })
                }
                (_, Some(opening))
                    if matches!(
                        self.check_opening_cash(ledger),
                        Verdict::Rejected {
                            reason: RejectReason::IncompleteHistory
                        }
                    ) =>
                {
                    push(subject.clone(), Need::UnexplainedChange { opening })
                }
                (Some(_) | None, Some(_)) | (None, None) => {}
            }
            // Only the postings after the opening are conditions of the account.
            let after: std::collections::BTreeSet<&String> = self
                .cash_after(ledger)
                .into_iter()
                .map(|(id, _)| id)
                .collect();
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
            for (id, posting) in ledger.postings.iter().filter(|(id, _)| after.contains(id)) {
                if let Some(inputs) = ledger.order_fee_inputs.get(id) {
                    // A fee on an order the desk did not send is taken as the venue states it
                    // (`View::check_recorded_posting`): it needs the fill it is the fee of, and
                    // nothing of the declared schedule.
                    if !self.desk_submitted(ledger, &inputs.order_id) {
                        match ledger.fills.get(&inputs.record_id) {
                            None => push(
                                subject.clone(),
                                Need::RecordedOccurrence {
                                    posting_id: id.clone(),
                                },
                            ),
                            Some(fill)
                                if fill.order_id != inputs.order_id
                                    || fill.fee.neg() != posting.amount =>
                            {
                                push(
                                    subject.clone(),
                                    Need::ConflictingRecords {
                                        details: vec![format!(
                                            "fee {id} disagrees with its fill {}",
                                            inputs.record_id
                                        )],
                                    },
                                )
                            }
                            Some(_) => {}
                        }
                        continue;
                    }
                    if inputs.effective_at.is_none() {
                        push(
                            subject.clone(),
                            Need::OccurrenceEffectiveTime {
                                posting_id: id.clone(),
                            },
                        );
                    }
                    if !ledger
                        .occurrence_sources
                        .get(&inputs.occurrence_id)
                        .is_some_and(|sources| {
                            sources.iter().any(|record| {
                                record.record_id == inputs.record_id
                                    && self.has_retained_source(&record.source)
                            })
                        })
                    {
                        push(
                            subject.clone(),
                            Need::RetainedOccurrenceSource {
                                posting_id: id.clone(),
                            },
                        );
                    }
                    // Applicability does not depend on having the complete execution prefix.
                    // Resolve it independently so an earlier prefix failure cannot hide an
                    // ambiguous law or an unestablished condition of the published schedule.
                    let needs_term = match self.cumulative_fee_term(origin, account, inputs) {
                        Ok(declaration) => !declaration.unresolved.is_empty(),
                        Err(reason) => {
                            if matches!(
                                reason,
                                RejectReason::AccountConflict | RejectReason::DuplicatePosting
                            ) {
                                push(
                                    subject.clone(),
                                    Need::ConflictingRecords {
                                        details: vec![format!(
                                            "conflicting native order fee prefix {id}"
                                        )],
                                    },
                                );
                                false
                            } else {
                                true
                            }
                        }
                    };
                    if needs_term {
                        push(
                            subject.clone(),
                            Need::ApplicablePostingTerm {
                                posting_id: id.clone(),
                                posting_kind: Some("cumulative_order_fee".to_owned()),
                            },
                        );
                    }
                    // A missing cumulative amount (including an unestablished denomination)
                    // is also independent of whether a governing term can be selected.
                    if inputs.cumulative_quantity.is_none() || inputs.cumulative_fee.is_none() {
                        push(
                            subject.clone(),
                            Need::OrderFeePrefix {
                                posting_id: id.clone(),
                                order_id: inputs.order_id.clone(),
                            },
                        );
                    }
                    let checked =
                        match self.order_fee_application(origin, account, &ledger.asset, id) {
                            Ok(application) => {
                                if !application.unresolved_scope.is_empty() {
                                    push(
                                        subject.clone(),
                                        Need::ApplicablePostingTerm {
                                            posting_id: id.clone(),
                                            posting_kind: Some("cumulative_order_fee".to_owned()),
                                        },
                                    );
                                }
                                // Scope evidence and native prefix completeness are independent.
                                // Report a missing earlier execution even when entry provenance
                                // has also not arrived.
                                application.check_amount()
                            }
                            Err(reason) => Verdict::Rejected { reason },
                        };
                    match checked {
                        Verdict::Rejected {
                            reason: RejectReason::IncompleteHistory,
                        } => push(
                            subject.clone(),
                            Need::OrderFeePrefix {
                                posting_id: id.clone(),
                                order_id: inputs.order_id.clone(),
                            },
                        ),
                        Verdict::Rejected {
                            reason: RejectReason::AccountConflict | RejectReason::DuplicatePosting,
                        } => push(
                            subject.clone(),
                            Need::ConflictingRecords {
                                details: vec![format!("conflicting native order fee prefix {id}")],
                            },
                        ),
                        Verdict::Rejected { .. } => push(
                            subject.clone(),
                            Need::ApplicablePostingTerm {
                                posting_id: id.clone(),
                                posting_kind: Some("cumulative_order_fee".to_owned()),
                            },
                        ),
                        // An actual charged-versus-published discrepancy is a refutation, not
                        // a missing occurrence or permission to substitute an empirical law.
                        Verdict::Established { .. } | Verdict::Refuted { .. } => {}
                    }
                    continue;
                }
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
                // The positions open at the first inventory kept since custody began.
                let opening = custody
                    .and_then(|custody| ledger.snapshots.range(custody..).next())
                    .map(|(cut, _)| *cut);
                if matches!(
                    self.check_account_positions(origin, account),
                    Verdict::Rejected {
                        reason: RejectReason::IncompleteHistory
                    }
                ) {
                    match (custody, opening) {
                        (Some(custody_start), None) => {
                            push(Subject::Account, Need::Opening { custody_start })
                        }
                        (_, Some(opening)) => {
                            push(Subject::Account, Need::UnexplainedChange { opening })
                        }
                        (None, None) => {}
                    }
                }
                if !ledger.conflicts.is_empty() {
                    push(
                        Subject::Account,
                        Need::ConflictingRecords {
                            details: ledger.conflicts.clone(),
                        },
                    );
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
                    // Only the postings received after the opening are conditions of the account.
                    for id in position.postings.keys().filter(|id| {
                        opening.is_some_and(|opening| {
                            position.received.get(*id).is_some_and(|received| *received > opening)
                        })
                    }) {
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
        for declaration in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(declaration, at) {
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

    /// Every cited version must have retained bytes. A source identifier or a digest-only
    /// observation does not establish what the publisher said.
    pub fn retained_governing_source(
        &self,
        declaration: &crate::VenueTermRecord,
    ) -> Option<SourceVersion> {
        self.retained_governing_sources(declaration)?
            .into_iter()
            .next()
    }

    /// Retain every source needed by a compound term, including secondary citations. The
    /// single-source accessor remains convenient for scalar laws; fee applications pin all of
    /// their governing documents alongside all of their native execution records.
    ///
    /// What the view holds is that the publisher's bytes are retained under each cited version:
    /// a revision of the cited source whose digest is the cited one, with a body the view checked
    /// (`SourceRevision::has_body`; the blob-storage flag alone is diagnostic and retains nothing).
    /// That holds for any body, a PDF or a workbook as much as text.
    /// Whether the quoted passage is in that version is not the view's to judge, since it reads no
    /// document's text layer: reading's control locates every declared citation through
    /// `SourceText` (reading/tests/citations_locate.rs).
    pub fn retained_governing_sources(
        &self,
        declaration: &crate::VenueTermRecord,
    ) -> Option<Vec<SourceVersion>> {
        let mut sources = Vec::new();
        if declaration.provenance.is_empty() {
            return None;
        }
        for citation in &declaration.provenance {
            let source = &citation.version.source;
            if source.id().registry().is_empty() || source.id().code().is_empty() {
                return None;
            }
            // A citation that quotes nothing cites no passage.
            if citation.from.is_empty() || citation.through.is_empty() {
                return None;
            }
            // A historical posting can cite an earlier revision of its named publisher
            // document. Identical bytes under an unrelated source never supply that identity.
            let version = self
                .source_lineage(source)?
                .revisions
                .iter()
                .find(|revision| revision.version == citation.version && revision.has_body())?
                .version
                .clone();
            if !sources.contains(&version) {
                sources.push(version);
            }
        }
        Some(sources)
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

    fn cumulative_fee_term(
        &self,
        origin: &str,
        account: &str,
        inputs: &OrderFeeInputs,
    ) -> Result<FeeDeclaration, exact::certificate::RejectReason> {
        use crate::terms::{build_term_context, is_term_active_at, scope_specificity};
        use crate::{FeeFormulaSpec, OrderFeeFoldSpec, RateSource, VenueTermRule};
        use exact::certificate::RejectReason;
        let at = inputs
            .effective_at
            .as_ref()
            .ok_or(RejectReason::PostingTermMissing)?;
        let code = String::from_utf8_lossy(inputs.listing.id().code());
        let entry = self.api_entry(origin, account, inputs)?;
        let tags = inputs.fee_tags(entry)?;
        let context = build_term_context(&code, None, &tags);
        let select = |role, applies: fn(&VenueTermRule) -> bool| {
            let mut candidates = Vec::new();
            for declaration in self.structural_venue_terms_for(origin) {
                if !is_term_active_at(declaration, at) || !applies(&declaration.rule) {
                    continue;
                }
                if declaration.scope.role == role
                    && declaration.scope.when.iter().all(|condition| {
                        context
                            .get(&condition.term)
                            .is_none_or(|value| condition.values.contains(value))
                    })
                {
                    candidates.push((declaration.scope.when.len(), declaration));
                }
            }
            let max = candidates.iter().map(|(score, _)| *score).max()?;
            candidates.retain(|(score, _)| *score == max);
            (candidates.len() == 1).then(|| candidates[0].1)
        };
        let role = inputs.role.ok_or(RejectReason::PostingTermMissing)?;
        let formula = select(Some(role), |rule| {
            matches!(rule, VenueTermRule::FeeFormula(_))
        })
        .ok_or(RejectReason::PostingTermMissing)?;
        let fold = select(None, |rule| matches!(rule, VenueTermRule::OrderFeeFold(_)))
            .ok_or(RejectReason::PostingTermMissing)?;
        // The contract a fill is of is its listing's own, chosen as every reader of the listing
        // chooses it (`scope_specificity`, as the state's contract selection does): a condition
        // holds only where the listing, as of the fill, or the order states it. The tolerance
        // above, where a condition the fee context does not state still applies and is carried as
        // unresolved scope, is for what an order's fee depends on. For a contract it made a
        // declaration scoped to one equity index's windows the contract of every listing whose
        // fee context names no asset class, and four such declarations left none.
        let listing = self.listing_at(&inputs.listing, at);
        let listing_context = build_term_context(&code, listing.as_ref(), &tags);
        let contract = {
            let mut candidates = Vec::new();
            for declaration in self.structural_venue_terms_for(origin) {
                if !is_term_active_at(declaration, at)
                    || !matches!(declaration.rule, VenueTermRule::ContractSpec(_))
                {
                    continue;
                }
                if let Some(score) = scope_specificity(&declaration.scope, None, &listing_context) {
                    candidates.push((score, declaration));
                }
            }
            let max = candidates
                .iter()
                .map(|(score, _)| *score)
                .max()
                .ok_or(RejectReason::PostingTermMissing)?;
            candidates.retain(|(score, _)| *score == max);
            match candidates.as_slice() {
                [(_, only)] => *only,
                _ => return Err(RejectReason::PostingTermMissing),
            }
        };
        let VenueTermRule::FeeFormula(FeeFormulaSpec::Quadratic {
            rate: RateSource::Const(rate),
            trade_rounding: None,
        }) = &formula.rule
        else {
            return Err(RejectReason::PostingTermMissing);
        };
        let VenueTermRule::OrderFeeFold(OrderFeeFoldSpec::CumulativeCap {
            rounding,
            quantum,
            empirical_buy_per_price_level,
        }) = &fold.rule
        else {
            return Err(RejectReason::PostingTermMissing);
        };
        let VenueTermRule::ContractSpec(spec) = &contract.rule else {
            return Err(RejectReason::PostingTermMissing);
        };
        let full_payout = spec
            .full_payout
            .as_ref()
            .ok_or(RejectReason::PostingTermMissing)?;
        let mut sources = Vec::new();
        if let Some(pair) = entry {
            sources.extend_from_slice(pair);
        }
        let mut unresolved = Vec::new();
        let mut identity = vec!["cumulative-fee-term".to_owned(), origin.to_owned()];
        // The contract's conditions all hold of the listing's own context, so none is unresolved.
        for (declaration, stated) in [(formula, &context), (fold, &context), (contract, &listing_context)] {
            identity.push(declaration.id.clone());
            for condition in &declaration.scope.when {
                if !stated.contains_key(&condition.term) && !unresolved.contains(condition) {
                    unresolved.push(condition.clone());
                }
            }
            for source in self
                .retained_governing_sources(declaration)
                .ok_or(RejectReason::PostingTermMissing)?
            {
                identity.push(String::from_utf8_lossy(source.source.id().registry()).into_owned());
                identity.push(String::from_utf8_lossy(source.source.id().code()).into_owned());
                identity.push(String::from_utf8(source.digest.lower_hex()).expect("hex is UTF-8"));
                if !sources.contains(&source) {
                    sources.push(source);
                }
            }
        }
        let parts: Vec<_> = identity.iter().map(String::as_str).collect();
        Ok(FeeDeclaration {
            term: exact::conservation::CumulativeFeeTerm {
                id: evidence_identity(&parts),
                rate: rate.clone(),
                rounding: *rounding,
                quantum: quantum.clone(),
                full_payout: full_payout.clone(),
            },
            sources,
            unresolved,
            empirical_buy_per_price_level: *empirical_buy_per_price_level,
        })
    }

    /// Bind an actual fee posting to its native execution prefix and the uniquely compatible,
    /// retained published fee declaration. Unknown applicability conditions are preserved in
    /// `unresolved_scope`; they cannot be filled by a numerical fit or an unrelated native tag.
    pub fn order_fee_application(
        &self,
        origin: &str,
        account: &str,
        asset: &exact::name::Asset,
        posting_id: &str,
    ) -> Result<OrderFeeApplication, exact::certificate::RejectReason> {
        use exact::certificate::RejectReason;
        use exact::conservation::{OrderFeeOccurrence, TermPosting};
        use exact::fees::FillTerm;
        use exact::num::Cmp;
        let ledger = self
            .account(origin, account, asset)
            .ok_or(RejectReason::PostingTermMissing)?;
        if !ledger.conflicts.is_empty() {
            return Err(RejectReason::AccountConflict);
        }
        let target = ledger
            .order_fee_inputs
            .get(posting_id)
            .ok_or(RejectReason::PostingTermMissing)?;
        let through = target
            .cumulative_quantity
            .as_ref()
            .ok_or(RejectReason::IncompleteHistory)?;
        let FeeDeclaration {
            term,
            mut sources,
            unresolved: mut unresolved_scope,
            empirical_buy_per_price_level,
        } = self.cumulative_fee_term(origin, account, target)?;
        let intent = ledger.fills.get(&target.record_id)
            .ok_or(RejectReason::PostingTermMissing)?.intent;
        let mut ordered = Vec::new();
        for inputs in ledger.order_fee_inputs.values() {
            if inputs.order_id != target.order_id {
                continue;
            }
            let cumulative = inputs
                .cumulative_quantity
                .as_ref()
                .ok_or(RejectReason::IncompleteHistory)?;
            if cumulative.compare(through) != Cmp::Greater {
                ordered.push((cumulative, inputs));
            }
        }
        ordered.sort_by(|(a, _), (b, _)| match a.compare(b) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        });
        let mut prefix = Vec::new();
        let mut posting_ids = Vec::new();
        let mut record_ids = Vec::new();
        let mut previous_time: Option<&UtcInstant> = None;
        for (cumulative_quantity, inputs) in ordered {
            if inputs.order_id.is_empty()
                || inputs.record_id.is_empty()
                || inputs.listing != target.listing
                || inputs.role != target.role
                || ledger.posting_terms.contains_key(&inputs.posting_id)
            {
                return Err(RejectReason::AccountConflict);
            }
            let at = inputs
                .effective_at
                .as_ref()
                .ok_or(RejectReason::PostingTermMissing)?;
            if previous_time
                .is_some_and(|previous| at.ticks_ns().compare(previous.ticks_ns()) == Cmp::Less)
            {
                return Err(RejectReason::AccountConflict);
            }
            previous_time = Some(at);
            let applicable = self.cumulative_fee_term(origin, account, inputs)?;
            if applicable.term != term
                || applicable.empirical_buy_per_price_level != empirical_buy_per_price_level
            {
                return Err(RejectReason::PostingTermMissing);
            }
            for source in applicable.sources {
                if !sources.contains(&source) {
                    sources.push(source);
                }
            }
            for condition in applicable.unresolved {
                if !unresolved_scope.contains(&condition) {
                    unresolved_scope.push(condition);
                }
            }
            let posting = ledger
                .postings
                .get(&inputs.posting_id)
                .ok_or(RejectReason::PostingTermMissing)?;
            let fill = ledger
                .fills
                .get(&inputs.record_id)
                .ok_or(RejectReason::PostingTermMissing)?;
            if fill.order_id != inputs.order_id
                || fill.intent != intent
                || fill.listing != inputs.listing
                || fill.qty != inputs.quantity
                || fill.price != inputs.outlay_price
                || posting.amount != fill.fee.neg()
                || posting.effective_at != inputs.effective_at
            {
                return Err(RejectReason::AccountConflict);
            }
            let retained: Vec<_> = ledger
                .occurrence_sources
                .get(&inputs.occurrence_id)
                .into_iter()
                .flatten()
                .filter(|record| {
                    record.record_id == inputs.record_id && self.has_retained_source(&record.source)
                })
                .collect();
            if retained.is_empty() {
                return Err(RejectReason::PostingTermMissing);
            }
            for record in retained {
                if !sources.contains(&record.source) {
                    sources.push(record.source.clone());
                }
            }
            prefix.push(OrderFeeOccurrence {
                id: inputs.occurrence_id,
                fill: FillTerm {
                    qty: inputs.quantity.clone(),
                    yes_price: inputs.yes_price.clone(),
                    outlay_price: inputs.outlay_price.clone(),
                },
                cumulative_quantity: cumulative_quantity.clone(),
                cumulative_fee: inputs
                    .cumulative_fee
                    .clone()
                    .ok_or(RejectReason::IncompleteHistory)?,
                amount: posting.amount.clone(),
            });
            posting_ids.push(inputs.posting_id.clone());
            record_ids.push(inputs.record_id.clone());
        }
        let actual = ledger
            .postings
            .get(posting_id)
            .ok_or(RejectReason::PostingTermMissing)?;
        Ok(OrderFeeApplication {
            order_id: target.order_id.clone(),
            posting_ids,
            record_ids,
            posting: TermPosting {
                occurrence_id: target.occurrence_id,
                term_id: term.id,
                amount: actual.amount.clone(),
            },
            prefix,
            term,
            sources,
            unresolved_scope,
            empirical_buy_per_price_level,
            buy: intent.is_buy(),
        })
    }
}

/// The price a fee schedule reads for a fill: a quadratic schedule the contract's YES price, any
/// other the price paid or received on the side traded.
fn schedule_price<'a>(schedule: &exact::fees::FeeSchedule, inputs: &'a OrderFeeInputs) -> &'a Q {
    use exact::fees::FeeSchedule;
    match schedule {
        FeeSchedule::Quadratic { .. }
        | FeeSchedule::QuadraticCumulative { .. }
        | FeeSchedule::QuadraticAccumulator { .. } => &inputs.yes_price,
        FeeSchedule::Zero
        | FeeSchedule::PerContract { .. }
        | FeeSchedule::Notional { .. }
        | FeeSchedule::FlatTicket { .. }
        | FeeSchedule::MinTicketPerContract { .. }
        | FeeSchedule::MinTicketNotional { .. }
        | FeeSchedule::TieredNotional { .. }
        | FeeSchedule::CarryFinancing { .. } => &inputs.outlay_price,
        FeeSchedule::Composite { parts, .. } => {
            if parts
                .iter()
                .any(|part| matches!(part, exact::fees::FeeComponent::Quadratic { .. }))
            {
                &inputs.yes_price
            } else {
                &inputs.outlay_price
            }
        }
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
crate::encoding::record!(RetainedSourceDocument { version, held });
crate::encoding::choice!(Held {
    0 => Bytes(f0),
    1 => Stored { len },
});
