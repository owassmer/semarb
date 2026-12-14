//! Private delivery witnesses. A request, its rows and its end marker can
//! prove an observation population. They are NOT cash or posting history.
use super::{AccountLedger, Key, Stamp, View};
use exact::{
    instant::{civil, Date, Offset, Time},
    name::{Agreement, Scoped},
    num::{Cmp, Int, Mag, Sign, Q},
    schema::{Digest, ParamValue, Side},
};
use std::collections::BTreeMap;

#[derive(Clone, PartialEq, Eq)]
pub struct Record {
    pub seq: u64,
    pub stamp: Stamp,
    pub digest: Digest,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Window {
    pub run_id: u64,
    pub began: u64,
    pub stream: u64,
    pub roster: Record,
    pub request: Record,
    pub id: Option<i32>,
    pub end: Record,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Summary {
    pub window: Window,
    pub total: Record,
    pub available: Record,
    pub net_liquidation: Option<Record>,
    pub fields: BTreeMap<String, Vec<Record>>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Positions {
    pub window: Window,
    pub rows: BTreeMap<Key, Record>,
}
#[derive(Clone, PartialEq, Eq)]
pub struct Preview {
    pub window: Window,
    pub listing: Key,
    pub contract: i32,
    pub exchange: String,
    pub asset: Key,
    pub side: Side,
    pub quantity: Q,
    pub limit: Q,
    pub tif: String,
    pub initial: Option<Q>,
    pub maintenance: Option<Q>,
    pub equity_with_loan: Option<Q>,
    pub fee: Option<Q>,
    pub fee_currency: Option<Key>,
}

/// A bounded execution inquiry reports only its delivered rows, never
/// unreported fees, cash movements, earlier activity or other API clients.
#[derive(Clone, PartialEq, Eq)]
pub struct Executions {
    pub window: Window,
    pub days: i32,
    pub rows: Vec<Record>,
}

/// Connected union of overlapping, completed, empty execution inquiries.
/// The account's activity history survives transport and process rotation.
/// The current roster, inventory and spendable funds must still be reacquired.
#[derive(Clone, Copy)]
pub struct ExecutionSpan {
    pub first_cut: u64,
    pub last_cut: u64,
    pub from_ns: u64,
    pub through_ns: u64,
}
impl Executions {
    fn extend(&self, previous: Option<ExecutionSpan>) -> Option<ExecutionSpan> {
        let end = &self.window.end;
        let through_ns = self.window.request.stamp.wall_ns;
        if !self.rows.is_empty() || self.days <= 0 || through_ns > end.stamp.wall_ns {
            return None;
        }
        let Ok(days) = u64::try_from(self.days) else {
            return None;
        };
        // Use the later end for the earliest instant and the earlier
        // request for the latest, so delivery latency cannot bridge a hole.
        let from_ns = end
            .stamp
            .wall_ns
            .checked_sub(days.checked_mul(86_400_000_000_000)?)?;
        if from_ns > through_ns {
            return None;
        }
        let mut span = ExecutionSpan {
            first_cut: end.seq,
            last_cut: end.seq,
            from_ns,
            through_ns,
        };
        if let Some(prior) = previous {
            if prior.last_cut < self.window.request.seq
                && prior.through_ns >= from_ns
                && prior.through_ns <= through_ns
                && prior.from_ns < from_ns
            {
                span.first_cut = prior.first_cut;
                span.from_ns = prior.from_ns;
            }
        }
        Some(span)
    }
}

/// The statement is the posting anchor. Later broker reports confirm the
/// state at their own cuts and cannot move the statement's closing date.
pub struct Statement<'a> {
    pub entity: &'a str,
    pub opened: &'a str,
    pub through: &'a str,
    pub cut: u64,
}

fn day(text: &str) -> Option<Int> {
    if text.len() != 8 || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let number = |s: &str| s.bytes().fold(0u64, |n, b| n * 10 + u64::from(b - b'0'));
    civil(
        &Date {
            year: Mag::from_u64(number(&text[..4])),
            month: Mag::from_u64(number(&text[4..6])),
            day: Mag::from_u64(number(&text[6..])),
        },
        &Time::StartOfDay,
        &Offset::Universal,
    )
}

#[derive(Clone, PartialEq, Eq)]
pub struct Managed {
    pub stream: u64,
    pub began: u64,
    pub run_id: u64,
    pub source: Record,
}

#[derive(Clone, PartialEq, Eq)]
pub enum Report {
    Managed(Managed),
    Summary {
        asset: Key,
        summary: Box<Summary>,
    },
    SummaryUpdate {
        asset: Key,
        stream: u64,
        id: i32,
        row: Record,
    },
    Positions(Positions),
    Preview(Box<Preview>),
    Executions(Executions),
}
#[derive(Clone, PartialEq, Eq)]
pub struct Delivery {
    pub origin: String,
    pub account: String,
    pub report: Report,
}

#[derive(Clone, Default)]
pub(super) struct Reports {
    changed_at: Option<u64>,
    designated: BTreeMap<(String, String), u64>,
    managed: BTreeMap<(String, String, u64), Managed>,
    summaries: BTreeMap<(String, String, Key), Summary>,
    positions: BTreeMap<(String, String), Positions>,
    previews: BTreeMap<(String, String, Key), Preview>,
    executions: BTreeMap<(String, String), Executions>,
    // Last complete batch, by account and currency. Partial refreshes must
    // never borrow the other two reports from the preceding batch.
    batches: BTreeMap<(String, String, Key), [u64; 3]>,
}
impl Reports {
    fn populations(&self) -> [usize; 5] {
        [
            self.managed.len(),
            self.summaries.len(),
            self.positions.len(),
            self.executions.len(),
            self.previews.len(),
        ]
    }
    pub(super) fn retire(&mut self, origin: &str, stream: u64, cut: u64) {
        let before = self.populations();
        self.managed
            .retain(|(o, _, s), _| o != origin || *s != stream);
        self.summaries
            .retain(|(o, _, _), s| o != origin || s.window.stream != stream);
        self.positions
            .retain(|(o, _), s| o != origin || s.window.stream != stream);
        self.executions
            .retain(|(o, _), s| o != origin || s.window.stream != stream);
        self.previews
            .retain(|(o, _, _), s| o != origin || s.window.stream != stream);
        if before != self.populations() {
            self.changed_at = Some(cut);
        }
    }
}
impl View {
    /// Physical receipt which completed or revoked a private report. Some
    /// report boundaries (notably an empty roster) have no balance event.
    pub fn last_keeper_change(&self) -> Option<u64> {
        self.keeper_reports.changed_at
    }
    /// Publish only after the native events have been applied. No change to
    /// the meaning, sequence or coverage horizon of any of their values.
    pub fn record_keeper_delivery(&mut self, delivery: Delivery) {
        let Delivery {
            origin,
            account,
            report,
        } = delivery;
        let pair = (origin.clone(), account.clone());
        self.keeper_reports.changed_at = self.cut_u64().checked_sub(1);
        match report {
            Report::Managed(m) => {
                self.keeper_reports
                    .managed
                    .insert((origin, account, m.stream), m);
            }
            Report::Summary { asset, summary } => {
                self.keeper_reports
                    .summaries
                    .insert((origin, account, asset), *summary);
            }
            Report::SummaryUpdate {
                asset,
                stream,
                id,
                row,
            } => {
                let Some(summary) = self
                    .keeper_reports
                    .summaries
                    .get_mut(&(origin, account, asset))
                else {
                    return;
                };
                // A subscription can repeat the exact same field after the
                // initial end marker. Keep the original population and end.
                // A changed packet supersedes the observation in the ledger
                // and fails summary_delivery until a new complete report.
                if summary.window.stream == stream
                    && summary.window.id == Some(id)
                    && row.seq > summary.window.end.seq
                    && row.stamp.monotonic_ns >= summary.window.end.stamp.monotonic_ns
                {
                    for field in [&mut summary.total, &mut summary.available]
                        .into_iter()
                        .chain(&mut summary.net_liquidation)
                    {
                        if field.digest == row.digest && row.seq > field.seq {
                            *field = row;
                            break;
                        }
                    }
                }
                return;
            }
            Report::Positions(p) => {
                self.keeper_reports.positions.insert((origin, account), p);
            }
            Report::Executions(e) => {
                let positions = self.account_positions.entry(pair.clone()).or_default();
                positions.execution_span = e.extend(positions.execution_span);
                self.keeper_reports.executions.insert((origin, account), e);
            }
            Report::Preview(p) => {
                self.keeper_reports
                    .previews
                    .insert((origin, account, p.listing.clone()), *p);
                return;
            }
        }
        let reports = &mut self.keeper_reports;
        let (Some(positions), Some(executions)) =
            (reports.positions.get(&pair), reports.executions.get(&pair))
        else {
            return;
        };
        for (key, summary) in &reports.summaries {
            if key.0 != pair.0 || key.1 != pair.1 {
                continue;
            }
            let windows = [&summary.window, &positions.window, &executions.window];
            let previous = reports.batches.get(key).and_then(|b| b.iter().max());
            if windows.iter().all(|w| {
                w.roster == summary.window.roster
                    && w.stream == summary.window.stream
                    && w.began == summary.window.began
                    && w.run_id == summary.window.run_id
                    && previous.is_none_or(|seq| w.request.seq > *seq)
            }) {
                reports
                    .batches
                    .insert(key.clone(), windows.map(|w| w.end.seq));
            }
        }
    }

    pub fn statement(&self, ledger: &AccountLedger) -> Option<Statement<'_>> {
        let scope = Agreement::of(Scoped::of(b"statement_identity", ledger.account.as_bytes()));
        let params = self.account_term_params(&ledger.origin, &ledger.account, &scope)?;
        let field = |name: &[u8]| {
            let item = params.iter().find(|p| p.quantity.id().code() == name)?;
            let ParamValue::Quantity { quantity } = &item.value else {
                return None;
            };
            match std::str::from_utf8(quantity.id().code()) {
                Ok(s) if !s.is_empty() => Some(s),
                _ => None,
            }
        };
        let history = ledger
            .inception_completions
            .get(&ledger.active_inception_completion?)?;
        let source = ledger.attestation_sources.get(&history.attestation_cut)?;
        let opened = field(b"opened")?;
        let through = field(b"through")?;
        if opened > through
            || day(opened).is_none()
            || day(through).is_none()
            || field(b"statement")?.as_bytes() != source.digest.lower_hex()
            || !history.sources.contains(source)
            || self.retained_account_evidence(source).is_none()
        {
            return None;
        }
        Some(Statement {
            entity: field(b"entity")?,
            opened,
            through,
            cut: history.attestation_cut,
        })
    }

    /// A matching amount alone is insufficient. Join the actual account
    /// summary, complete inventory and unfiltered activity inquiry to the
    /// same statement, account, roster and live session. No posting or
    /// position change may be explained away by a later equal balance.
    pub fn statement_confirmation(&self, ledger: &AccountLedger) -> Option<&Summary> {
        let summary = self.summary_delivery(ledger)?;
        let origin = &ledger.origin;
        let account = &ledger.account;
        let positions = self.position_delivery(origin, account)?;
        let executions = self.execution_delivery(origin, account)?;
        let managed = self.managed_account(origin, account)?;
        let key = (
            origin.clone(),
            account.clone(),
            super::scoped_key(ledger.asset.id()),
        );
        let windows = [&summary.window, &positions.window, &executions.window];
        if self.keeper_reports.batches.get(&key) != Some(&windows.map(|w| w.end.seq))
            || managed.source != summary.window.roster
            || managed.stream != summary.window.stream
        {
            return None;
        }
        let anchor = self.statement(ledger)?;
        if self
            .capital_environment_term(origin, &self.current_utc()?)
            .and_then(|(_, spec)| spec.statement_entity.as_deref())
            .is_some_and(|entity| entity != anchor.entity)
        {
            return None;
        }
        let inventory = self.account_positions(origin, account)?;
        let history = ledger
            .inception_completions
            .get(&ledger.active_inception_completion?)?;
        if inventory.covered_inventory_cut != Some(anchor.cut)
            || inventory.last_quantity_change > anchor.cut
            || inventory.latest_posting_cut.is_some_and(|s| s > anchor.cut)
            || ledger.last_total_change > anchor.cut
            || !ledger.conflicts.is_empty()
            || ledger
                .postings
                .values()
                .any(|p| p.cut > history.first_received_cut)
            || self.accounts.values().any(|member| {
                member.origin == *origin
                    && member.account == *account
                    && member
                        .fills
                        .values()
                        .any(|f| f.cut > history.first_received_cut)
            })
            || windows
                .iter()
                .any(|w| w.request.seq <= history.first_received_cut || w.end.seq >= self.cut_u64())
            || history.sources.iter().any(|s| !self.has_retained_source(s))
        {
            return None;
        }
        let start = day(anchor.through)?;
        let span = inventory.execution_span?;
        let from = Int::of(Sign::Pos, Mag::from_u64(span.from_ns));
        if span.last_cut != executions.window.end.seq
            || matches!(from.compare(&start), Cmp::Greater)
            || windows.iter().any(|w| {
                let requested = Int::of(Sign::Pos, Mag::from_u64(w.request.stamp.wall_ns));
                matches!(requested.compare(&start), Cmp::Less)
            })
        {
            return None;
        }
        for row in [&summary.total, &summary.available]
            .into_iter()
            .chain(&summary.net_liquidation)
        {
            let source = ledger.attestation_sources.get(&row.seq)?;
            if source.digest != row.digest || self.retained_account_evidence(source).is_none() {
                return None;
            }
        }
        Some(summary)
    }

    pub(crate) fn covered_inventory_receipt(&self, origin: &str, account: &str) -> Option<u64> {
        let positions = self.account_positions(origin, account)?;
        let cut = positions.inventory_cut?;
        if positions.covered_inventory_cut == Some(cut) || positions.unchanged_since_covered() {
            return Some(cut);
        }
        self.accounts
            .values()
            .any(|ledger| {
                ledger.origin == origin
                    && ledger.account == account
                    && self.statement_confirmation(ledger).is_some()
            })
            .then_some(cut)
    }
    /// The operator's selection of a live account expires at the run boundary.
    /// This identifies the intended counterparty, not a balance or a grant.
    pub fn designate_account(&mut self, origin: &str, account: &str, seq: u64) {
        self.keeper_reports
            .designated
            .insert((origin.to_owned(), account.to_owned()), seq);
        self.keeper_reports.changed_at = Some(seq);
    }
    pub fn designated_account(&self, origin: &str, account: &str) -> Option<u64> {
        self.keeper_reports
            .designated
            .get(&(origin.to_owned(), account.to_owned()))
            .copied()
    }
    pub fn managed_account(&self, origin: &str, account: &str) -> Option<&Managed> {
        self.keeper_reports
            .managed
            .iter()
            .filter(|((o, a, _), m)| {
                o == origin
                    && a == account
                    && m.source.seq < self.cut_u64()
                    && m.began < m.source.seq
                    && !self.is_in_maintenance(origin)
            })
            .map(|(_, m)| m)
            .max_by_key(|m| m.source.seq)
    }
    /// Revisions supersede completed reports, even if the amount is equal.
    pub fn summary_delivery(&self, l: &AccountLedger) -> Option<&Summary> {
        let s = self.keeper_reports.summaries.get(&(
            l.origin.clone(),
            l.account.clone(),
            super::scoped_key(l.asset.id()),
        ))?;
        (Some(s.total.seq) == l.attested_cut
            && Some(s.available.seq) == l.available_cut
            && s.net_liquidation
                .as_ref()
                .is_none_or(|n| Some(n.seq) == l.net_liquidation_cut)
            && s.window.end.seq < self.cut_u64()
            && !self.is_in_maintenance(&l.origin))
        .then_some(s)
    }
    pub fn position_delivery(&self, origin: &str, account: &str) -> Option<&Positions> {
        let p = self
            .keeper_reports
            .positions
            .get(&(origin.to_owned(), account.to_owned()))?;
        let current = self.account_positions(origin, account)?;
        if current.inventory_cut != Some(p.window.end.seq)
            || self.is_in_maintenance(origin)
            || current.evidence_cut != p.window.end.seq
            || !current.conflicts.is_empty()
            || current.positions.values().any(|pos| {
                pos.attestation
                    .as_ref()
                    .is_some_and(|a| a.cut > p.window.end.seq)
            })
        {
            return None;
        }
        Some(p)
    }
    pub fn execution_delivery(&self, origin: &str, account: &str) -> Option<&Executions> {
        self.keeper_reports
            .executions
            .get(&(origin.to_owned(), account.to_owned()))
    }
    pub fn execution_span(&self, origin: &str, account: &str) -> Option<ExecutionSpan> {
        self.account_positions(origin, account)?.execution_span
    }
    pub fn retire_keeper_stream(&mut self, origin: &str, stream: u64) {
        // SessionDecoder publishes report changes after folding the frame.
        if let Some(cut) = self.cut_u64().checked_sub(1) {
            self.keeper_reports.retire(origin, stream, cut);
        }
    }
    /// Latest matched hypothetical for each native claim. No eligibility
    /// follows; the broker may be pricing a different order or portfolio.
    pub fn preview_deliveries<'a>(
        &'a self,
        origin: &'a str,
        account: &'a str,
    ) -> impl Iterator<Item = &'a Preview> {
        self.keeper_reports
            .previews
            .iter()
            .filter_map(move |((o, a, _), p)| (o == origin && a == account).then_some(p))
    }
}
