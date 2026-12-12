//! Read-only shadow decisions. The exclusive cut belongs to a contiguous Desk fold, not
//! a caller-supplied View. Account evidence stays private and never enters a forecast.
//! There is no live order endpoint, synthetic opening balance or simulated fill here.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::decide::{decide_view, DecideConfig, ShadowAssessment};
use crate::settlement::journal::Journal;
use reading::corpus::Corpus;

use exact::fees::CashCheck;
use exact::funding::Funded;
use exact::num::Q;
use exact::schema::SourceVersion;
use tape::record::Record;
use view::source::ConservationEvidence;
use view::{AccountLedger, Stamp, View};

use crate::economic::EconomicDecision;
use crate::persistence::{self, PreparedDecision};
use crate::Desk;

/// A value and its own receipt. Separate keeper messages need not be contemporaneous.
/// Absence of a document is not equivalent to a recorded zero.
pub struct Observation<'a> {
    pub value: &'a Q,
    pub sequence: u64,
    pub stamp: Stamp,
    pub retained_source: Option<&'a SourceVersion>,
}

pub struct Cash<'a> {
    pub ledger: &'a AccountLedger,
    pub total: Option<Observation<'a>>,
    pub available: Option<Observation<'a>>,
    pub hold: Option<Observation<'a>>,
    pub net_liquidation: Option<Observation<'a>>,
    /// Window arithmetic only. The whole-account verdict below additionally checks
    /// inception, immutable sources, posting laws, conflicts and position inventory.
    pub arithmetic: CashCheck,
    /// The same source-conservation and outstanding-reserve check as custody,
    /// before any new act. This is native headroom, not authorization, evidence
    /// of a production environment, or a claim of fungibility across accounts.
    pub headroom: Funded,
}

impl<'a> Cash<'a> {
    fn at(view: &'a View, ledger: &'a AccountLedger) -> Self {
        let observe = |value: &'a Option<Q>, seq: Option<u64>, stamp: Option<Stamp>| {
            let sequence = seq?;
            Some(Observation {
                value: value.as_ref()?,
                sequence,
                stamp: stamp?,
                retained_source: ledger
                    .attestation_sources
                    .get(&sequence)
                    .filter(|version| view.retained_account_evidence(version).is_some()),
            })
        };
        Self {
            ledger,
            total: observe(
                &ledger.attested_total_cash,
                ledger.attested_cut,
                ledger.attested_stamp,
            ),
            available: observe(
                &ledger.attested_available,
                ledger.available_cut,
                ledger.available_stamp,
            ),
            hold: observe(&ledger.attested_hold, ledger.hold_cut, ledger.hold_stamp),
            net_liquidation: observe(
                &ledger.attested_net_liquidation,
                ledger.net_liquidation_cut,
                ledger.net_liquidation_stamp,
            ),
            arithmetic: ledger.reconcile(),
            headroom: view.check_funded(&ledger.origin, &ledger.account, &ledger.asset, &Q::zero()),
        }
    }
}

/// A borrow prevents advancing to another receipt between valuation, inspection
/// of the keeper evidence, and preparation of the durable economic record.
pub struct ShadowCut<'a> {
    desk: &'a Desk,
    tape: &'a Path,
    forecasts: &'a [(u64, [u8; 32])],
    decision: EconomicDecision,
}

impl<'a> ShadowCut<'a> {
    pub fn decision(&self) -> &EconomicDecision {
        &self.decision
    }

    pub fn view(&self) -> &'a View {
        self.desk.view()
    }

    /// Include *all* native ledgers, even ones missing from the optimizer's pools.
    pub fn cash(&self) -> impl Iterator<Item = Cash<'a>> + 'a {
        let view = self.view();
        view.accounts().values().map(move |l| Cash::at(view, l))
    }

    /// A position-only account is a conservation question too, even without cash.
    pub fn conservation(&self) -> impl Iterator<Item = ConservationEvidence> + 'a {
        let view = self.view();
        let accounts: BTreeSet<_> = view
            .accounts()
            .keys()
            .map(|(origin, account, _)| (origin, account))
            .chain(view.all_account_positions().keys().map(|(o, a)| (o, a)))
            .collect();
        accounts
            .into_iter()
            .map(move |(origin, account)| view.conservation_evidence(origin, account))
    }

    pub fn blob_store(&self) -> tape::blob::BlobStore {
        self.desk.blob_store()
    }

    pub fn prepare(&self) -> Result<PreparedDecision, String> {
        persistence::prepare(self.view(), &self.decision)
    }
}

/// A historical or live sequence of decisions over one tape. Neither a restart
/// marker nor a retention jump is a new endowment. A failed fold cannot resume.
pub struct ShadowReplay {
    desk: Desk,
    failed: bool,
    last_source_records: u64,
    tape: PathBuf,
    forecasts: Vec<(u64, [u8; 32])>,
}

impl ShadowReplay {
    pub fn open(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<Self, String> {
        let mut desk = match archive {
            Some(dir) => Desk::open_view_only_with_archive(tape, dir),
            None => Desk::open_view_only(tape),
        }
        .map_err(|e| e.to_string())?;
        if let Some(dir) = blobs {
            desk.set_blob_dir(dir.to_owned());
        }
        Ok(Self {
            desk,
            failed: false,
            last_source_records: 0,
            tape: tape.to_owned(),
            forecasts: Vec::new(),
        })
    }

    pub fn next_sequence(&self) -> u64 {
        self.desk.counts().records
    }

    /// `None` means no further receipt at the current live tail. Never skip to a
    /// later record after an error, including an error in an unrelated channel.
    pub fn step(&mut self) -> Result<Option<u64>, String> {
        if self.failed {
            return Err("invalid shadow evidence prefix".into());
        }
        let expected = self.next_sequence();
        self.failed = true;
        let receipt = self.desk.step_with_events().map_err(|e| e.to_string())?;
        let seq = receipt.as_ref().map(|r| r.cut);
        if let Some(actual) = seq {
            if actual != expected {
                return Err(format!("expected sequence {expected}, received {actual}"));
            }
            if self.desk.counts().decode_errors != 0 {
                return Err(format!("decode failed at sequence {actual}"));
            }
        }
        if let Some((digest, _)) = receipt.and_then(|r| r.forecast_receipt) {
            self.forecasts.push((expected, digest));
        }
        self.failed = false;
        Ok(seq)
    }

    pub fn advance_to(&mut self, exclusive: u64) -> Result<(), String> {
        if self.failed || exclusive < self.next_sequence() {
            return Err("cannot reconstruct cut on this forward replay".into());
        }
        while self.next_sequence() < exclusive {
            if self.step()?.is_none() {
                return Err(format!("evidence ends before cut {exclusive}"));
            }
        }
        Ok(())
    }

    fn checked_view(&self) -> Result<&View, String> {
        let cut = self.desk.view().cut_u64();
        if self.failed || cut == 0 || self.next_sequence() != cut {
            return Err("shadow requires a nonempty contiguous prefix".into());
        }
        Ok(self.desk.view())
    }

    /// Follow the same sequence as cold replay. Appending the previous decision
    /// alone must not trigger an infinite stream of decisions about decisions.
    pub fn poll(&mut self) -> Result<Option<ShadowCut<'_>>, String> {
        while self.step()?.is_some() {}
        let count = self.next_sequence() - self.desk.counts().economic_decisions;
        if self.last_source_records == count {
            return Ok(None);
        }
        let decision = self.recompute()?;
        self.last_source_records = count;
        Ok(Some(ShadowCut {
            desk: &self.desk,
            tape: &self.tape,
            forecasts: &self.forecasts,
            decision,
        }))
    }

    fn recompute(&self) -> Result<EconomicDecision, String> {
        persistence::recompute(self.checked_view()?)
    }

    pub fn evaluate(&self) -> Result<ShadowCut<'_>, String> {
        Ok(ShadowCut {
            desk: &self.desk,
            tape: &self.tape,
            forecasts: &self.forecasts,
            decision: self.recompute()?,
        })
    }

    pub fn verify(&self, record: &Record) -> Result<(), String> {
        persistence::compare_record_with_blob_store(
            record,
            self.checked_view()?,
            &self.desk.blob_store(),
        )
    }
}

/// Reconstruct one issue, never at a later journal tail. Replay checks the model and its
/// public bindings; this is a conditional study, not a license for a model population.
pub fn assessment_at(journal: &Journal, index: usize) -> Result<ShadowAssessment, String> {
    let issue = &journal
        .entries()
        .get(index)
        .ok_or("no distinct physical issue")?
        .issue;
    ShadowAssessment::from_journal(
        journal,
        journal.tape_identity(),
        issue.manifest.cut,
        issue.seq,
        &issue.manifest.domain,
        issue.manifest.reading.as_ref(),
    )
}

/// Independent consumer of forecast receipts on a shadow cut. No journal is built in an
/// exact-only poll. Each physical receipt is checked before any later outcome is consumed.
#[derive(Default)]
pub struct IssuedComparisons {
    journal: Option<Journal>,
    source: Option<(PathBuf, PathBuf, PathBuf, bool)>,
    processed: usize,
    last_cut: u64,
    invalid: bool,
}

#[derive(Default)]
pub struct ComparisonCount {
    pub paired: usize,
    pub refused: usize,
    pub duplicates: usize,
}

impl IssuedComparisons {
    /// Write once, compare on restart. In verify mode even a missing file is an error.
    /// Failures invalidate this cursor, not the independent exact decision on `cut`.
    pub fn through(
        &mut self,
        cut: &ShadowCut<'_>,
        directory: &Path,
        verify: bool,
    ) -> Result<ComparisonCount, String> {
        if self.invalid
            || self.processed > cut.forecasts.len()
            || self.last_cut > cut.view().cut_u64()
        {
            return Err("invalid or backwards issue cursor".into());
        }
        self.invalid = true;
        let source = (
            cut.tape.to_owned(),
            cut.blob_store().root().to_owned(),
            directory.to_owned(),
            verify,
        );
        if self.source.as_ref().is_some_and(|s| s != &source) {
            return Err("different assessment source, destination or verification mode".into());
        }
        let mut count = ComparisonCount::default();
        for &(seq, digest) in &cut.forecasts[self.processed..] {
            if seq >= cut.view().cut_u64() {
                return Err("forecast receipt outside shadow cut".into());
            }
            if self.journal.is_none() {
                self.journal = Some(Journal::audit(&source.0, Some(source.1.clone()))?);
                self.source = Some(source.clone());
            }
            let journal = self.journal.as_mut().expect("opened receipt journal");
            let index = journal.entries().len();
            let duplicates = journal.duplicates();
            while journal.desk().view().cut_u64() <= seq {
                journal.step()?.ok_or("incomplete forecast prefix")?;
            }
            match journal.entries().get(index) {
                Some(entry) if entry.issue.seq == seq && entry.issue.manifest_sha256 == digest => {
                    let issue = &entry.issue;
                    let path = directory.join(format!(
                        "{}-{seq}.json",
                        tape::blob::digest_hex(&issue.tape)
                    ));
                    match assessment_at(journal, index) {
                        Ok(assessment) => {
                            let blobs = assessment.desk().blob_store();
                            let corpus = Corpus::from_view_with_loader(assessment.view(), |d| {
                                blobs.get_verified(d)
                            })?;
                            let summary = decide_view(
                                assessment.view(),
                                &corpus,
                                Some(&assessment),
                                &DecideConfig::default(),
                            );
                            persistence::comparison_file(&path, verify, |mut w| {
                                persistence::write_assessed_payload(&assessment, &summary, &mut w)
                            })?;
                            if matches!(summary.shadow, Some(Ok(_))) {
                                count.paired += 1;
                            } else {
                                count.refused += 1;
                            }
                        }
                        Err(reason) => {
                            // For example, the first issuance has no settled calibration stake.
                            // Never retrospectively promote it using labels visible at the tail.
                            let refusal = serde_json::json!({
                                "schema":1,"kind":"assessment_refused","tape":issue.tape,
                                "issue_seq":seq,"issued_law_sha256":digest,
                                "evidence_cut":issue.manifest.cut,"reason":reason
                            });
                            persistence::comparison_file(&path, verify, |w| {
                                serde_json::to_writer(w, &refusal).map_err(|e| e.to_string())
                            })?;
                            count.refused += 1;
                        }
                    }
                }
                None if journal.duplicates() > duplicates
                    && journal
                        .entries()
                        .iter()
                        .any(|e| e.issue.manifest_sha256 == digest) =>
                {
                    count.duplicates += 1;
                }
                _ => return Err(format!("different physical forecast at sequence {seq}")),
            }
            self.processed += 1;
        }
        self.last_cut = cut.view().cut_u64();
        self.invalid = false;
        Ok(count)
    }
}
