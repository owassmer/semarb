//! Read-only shadow decisions. The exclusive cut belongs to a contiguous Desk fold, not
//! a caller-supplied View. Account evidence stays private and never enters a forecast.
//! There is no live order endpoint, synthetic opening balance or simulated fill here.

use std::collections::BTreeSet;
use std::path::Path;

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
        let seq = self.desk.step_one().map_err(|e| e.to_string())?;
        if let Some(actual) = seq {
            if actual != expected {
                return Err(format!("expected sequence {expected}, received {actual}"));
            }
            if self.desk.counts().decode_errors != 0 {
                return Err(format!("decode failed at sequence {actual}"));
            }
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
            decision,
        }))
    }

    fn recompute(&self) -> Result<EconomicDecision, String> {
        persistence::recompute(self.checked_view()?)
    }

    pub fn evaluate(&self) -> Result<ShadowCut<'_>, String> {
        Ok(ShadowCut {
            desk: &self.desk,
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
