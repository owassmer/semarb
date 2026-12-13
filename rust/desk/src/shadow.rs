//! Read-only shadow decisions. The exclusive cut belongs to a contiguous Desk fold, not
//! a caller-supplied View. Account evidence stays private and never enters a forecast.
//! There is no live order endpoint, synthetic opening balance or simulated fill here.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::decide::{decide_view, DecideConfig, ShadowAssessment};
use crate::settlement::journal::{EconomicCursor, Journal, Prefix};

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
    archive: Option<&'a Path>,
    last_issue: Option<(u64, Prefix)>,
    decision: EconomicDecision,
    pub marks: Option<crate::economic::valuation::Marks>,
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
    valuation: Option<crate::economic::valuation::Cursor>,
    feed: Option<tape::live::Client>,
    tape: PathBuf,
    archive: Option<PathBuf>,
    prefix: Prefix,
    last_issue: Option<(u64, Prefix)>,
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
            valuation: None,
            feed: None,
            tape: tape.to_owned(),
            archive: archive.map(Path::to_path_buf),
            prefix: Prefix::default(),
            last_issue: None,
        })
    }

    /// Register for the next physical receipt before reading the cold
    /// prefix. The barrier is exclusive. Once crossed, never read the same
    /// prefix from the archive again, including on a subscriber failure.
    pub fn live(tape: &Path, archive: Option<&Path>, blobs: Option<&Path>) -> Result<Self, String> {
        let feed = tape::live::Client::connect(tape).map_err(|e| e.to_string())?;
        let mut replay = Self::open(tape, archive, blobs)?.with_valuation()?;
        replay.advance_to(feed.cut())?;
        replay.feed = Some(feed);
        Ok(replay)
    }

    /// Subscribe before the first envelope so original releases, revisions
    /// and withdrawals cannot be recovered from a later snapshot by mistake.
    pub fn with_valuation(mut self) -> Result<Self, String> {
        if self.failed || self.next_sequence() != 0 {
            return Err("valuation requires the original prefix".into());
        }
        self.desk.fold.subscribe_publications()?;
        self.valuation = Some(crate::economic::valuation::Cursor::default());
        Ok(self)
    }
    pub fn valuation(&self) -> Result<&crate::economic::valuation::Cursor, String> {
        if self.failed {
            return Err("invalid evidence prefix".into());
        }
        self.valuation
            .as_ref()
            .ok_or_else(|| "no public valuation subscription".into())
    }
    pub fn next_sequence(&self) -> u64 {
        self.desk.counts().records
    }

    /// `None` means no further receipt at the current live tail. Never skip to a
    /// later record after an error, including an error in an unrelated channel.
    pub fn step(&mut self) -> Result<Option<u64>, String> {
        self.receive(false)
    }
    pub fn receive_live(&mut self) -> Result<u64, String> {
        if self.feed.is_none() {
            return Err("not attached to the live sequencer".into());
        }
        self.receive(true)?
            .ok_or_else(|| "publication stream ended".into())
    }
    fn receive(&mut self, wait: bool) -> Result<Option<u64>, String> {
        if self.failed {
            return Err("invalid shadow evidence prefix".into());
        }
        let expected = self.next_sequence();
        self.failed = true;
        let receipt = if let Some(feed) = &mut self.feed {
            let next = if wait {
                feed.recv().map(Some)
            } else {
                feed.try_recv()
            }
            .map_err(|e| e.to_string())?;
            next.map(|env| self.desk.step_live_observed(&env, |e| self.prefix.push(e)))
                .transpose()
                .map_err(|e| e.to_string())?
        } else {
            self.desk
                .step_observed(|env| self.prefix.push(env))
                .map_err(|e| e.to_string())?
        };
        let seq = receipt.as_ref().map(|r| r.cut);
        if let Some(actual) = seq {
            if actual != expected {
                return Err(format!("expected sequence {expected}, received {actual}"));
            }
            if self.desk.counts().decode_errors != 0 {
                return Err(format!("decode failed at sequence {actual}"));
            }
        }
        if let (Some(v), Some(step)) = (&mut self.valuation, &receipt) {
            v.advance(self.desk.view(), step)?;
        }
        if receipt.is_some_and(|r| r.forecast_receipt.is_some()) {
            self.last_issue = Some((self.next_sequence(), self.prefix));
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
        let (decision, marks) = self.recompute()?;
        self.last_source_records = count;
        Ok(Some(ShadowCut {
            desk: &self.desk,
            tape: &self.tape,
            archive: self.archive.as_deref(),
            last_issue: self.last_issue,
            decision,
            marks,
        }))
    }

    fn recompute(
        &self,
    ) -> Result<(EconomicDecision, Option<crate::economic::valuation::Marks>), String> {
        let view = self.checked_view()?;
        if let Some(cursor) = &self.valuation {
            let input = cursor.compile(view)?;
            let marks = cursor.mark(view,&input)?;
            return Ok((crate::economic::decide_input_owned(input), Some(marks)));
        }
        Ok((persistence::recompute(view)?, None))
    }

    /// Independent output, never mixed into the public alert stream. Revoke
    /// even the last comparison when its basis disappears. A sink failure
    /// stops this reader rather than skipping the intervention.
    pub fn write_portfolios(&self,writer:&mut impl std::io::Write,bootstrap:bool)->Result<(),String>{
        let cursor=self.valuation()?;
        if cursor.repriced(bootstrap){
            let view=self.checked_view()?;
            let input=cursor.compile(view)?;
            let record=cursor.portfolio_record(view,&input);
            writeln!(writer,"{record}").map_err(|e|e.to_string())?;
        }
        Ok(())
    }
    /// Counterfactual only; no mutable desk, dispatch or persisted decision.
    pub fn sensitivity(&self,bindings:&reading::formula::Bindings)->Result<serde_json::Value,String>{
        self.inference(bindings,&reading::formula::image::VersionSpace::default())
    }
    /// Compare all still-compatible joint readings of this intervention.
    /// A version space is a diagnostic input, never an issued assessment.
    pub fn inference(&self, bindings:&reading::formula::Bindings, learned:&reading::formula::image::VersionSpace)->Result<serde_json::Value,String>{
        self.valuation()?.stress(self.checked_view()?,bindings,learned)
    }
    pub fn evaluate(&self) -> Result<ShadowCut<'_>, String> {
        let (decision, marks) = self.recompute()?;
        Ok(ShadowCut {
            desk: &self.desk,
            tape: &self.tape,
            archive: self.archive.as_deref(),
            last_issue: self.last_issue,
            decision,
            marks,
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
/// exact-only poll. Physical receipts are authenticated in order; the separate
/// economic cursor and the calibration grades stop at each original evidence cut.
#[derive(Default)]
pub struct IssuedComparisons {
    journal: Option<Journal>,
    source: Option<ComparisonSource>,
    economic: EconomicCursor,
    last_cut: u64,
    invalid: bool,
}

#[derive(PartialEq, Eq)]
struct ComparisonSource {
    tape: PathBuf,
    archive: Option<PathBuf>,
    blobs: PathBuf,
    directory: PathBuf,
    verify: bool,
}

#[derive(Default)]
pub struct ComparisonCount {
    pub paired: usize,
    pub refused: usize,
    pub duplicates: usize,
}

impl IssuedComparisons {
    /// Number of envelopes folded on the independent economic lane, including
    /// any reconstruction forced by a later issue citing an earlier cut.
    pub fn economic_records(&self) -> u64 {
        self.economic.records()
    }

    /// Write once, compare on restart. In verify mode even a missing file is an error.
    /// Failures invalidate this cursor, not the independent exact decision on `cut`.
    pub fn through(
        &mut self,
        cut: &ShadowCut<'_>,
        directory: &Path,
        verify: bool,
    ) -> Result<ComparisonCount, String> {
        self.through_with(cut, directory, verify, |_| Ok(()))
    }

    /// Lend each successfully reproduced pair to a read-only consumer at its
    /// exclusive evidence cut. No later quote or grade enters the borrowed view.
    pub fn through_with(
        &mut self,
        cut: &ShadowCut<'_>,
        directory: &Path,
        verify: bool,
        mut visit: impl FnMut(&ShadowAssessment) -> Result<(), String>,
    ) -> Result<ComparisonCount, String> {
        if self.invalid || self.last_cut > cut.view().cut_u64() {
            return Err("invalid or backwards issue cursor".into());
        }
        self.invalid = true;
        let source = ComparisonSource {
            tape: cut.tape.to_owned(),
            archive: cut.archive.map(Path::to_path_buf),
            blobs: cut.blob_store().root().to_owned(),
            directory: directory.to_owned(),
            verify,
        };
        if self.source.as_ref().is_some_and(|s| s != &source) {
            return Err("different assessment source, destination or verification mode".into());
        }
        let mut count = ComparisonCount::default();
        if let Some((end, prefix)) = cut.last_issue {
            if self.journal.is_none() {
                self.journal = Some(Journal::comparison_audit(
                    &source.tape,
                    source.blobs.clone(),
                    cut.archive,
                )?);
                self.source = Some(source);
            }
            let journal = self.journal.as_mut().expect("opened receipt journal");
            let duplicates = journal.duplicates();
            let indices = journal.advance_comparisons(end, prefix)?;
            count.duplicates = usize::try_from(journal.duplicates() - duplicates)
                .map_err(|_| "duplicate count overflow")?;
            for index in indices {
                let issue = journal.binding(index)?;
                let seq = issue.seq;
                let path = directory.join(format!(
                    "{}-{seq}.json",
                    tape::blob::digest_hex(&issue.tape)
                ));
                self.economic
                    .with_issue(journal, index, |result| -> Result<(), String> {
                        match result {
                            Ok((assessment, corpus)) => {
                                let summary = decide_view(
                                    assessment.view(),
                                    corpus,
                                    Some(assessment),
                                    &DecideConfig::default(),
                                );
                                persistence::comparison_file(&path, verify, |mut w| {
                                    persistence::write_assessed_payload(
                                        assessment, &summary, &mut w,
                                    )
                                })?;
                                if matches!(summary.shadow, Some(Ok(_))) {
                                    visit(assessment)?;
                                    count.paired += 1;
                                } else {
                                    count.refused += 1;
                                }
                            }
                            Err(reason) => {
                                let refusal = serde_json::json!({
                                    "schema":1,"kind":"assessment_refused","tape":issue.tape,
                                    "issue_seq":seq,"issued_law_sha256":issue.manifest_sha256,
                                    "evidence_cut":issue.manifest.cut,"reason":reason
                                });
                                persistence::comparison_file(&path, verify, |w| {
                                    serde_json::to_writer(w, &refusal).map_err(|e| e.to_string())
                                })?;
                                count.refused += 1;
                            }
                        }
                        Ok(())
                    })??;
            }
        } else if self.journal.is_some() {
            return Err("forecast prefix disappeared".into());
        }
        self.last_cut = cut.view().cut_u64();
        self.invalid = false;
        Ok(count)
    }
}
