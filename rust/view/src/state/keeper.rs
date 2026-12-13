//! Private delivery witnesses. A request, its rows and its end marker can
//! prove an observation population. They are NOT cash or posting history.
use super::{AccountLedger, Key, Stamp, View};
use exact::{
    num::Q,
    schema::{Digest, Side},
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

pub enum Report {
    Summary { asset: Key, summary: Box<Summary> },
    Positions(Positions),
    Preview(Box<Preview>),
    Executions(Executions),
}
pub struct Delivery {
    pub origin: String,
    pub account: String,
    pub report: Report,
}

#[derive(Clone, Default)]
pub(super) struct Reports {
    summaries: BTreeMap<(String, String, Key), Summary>,
    positions: BTreeMap<(String, String), Positions>,
    previews: BTreeMap<(String, String, Key), Preview>,
    executions: BTreeMap<(String, String), Executions>,
}
impl Reports {
    pub(super) fn retire(&mut self, origin: &str, stream: u64) {
        self.summaries
            .retain(|(o, _, _), s| o != origin || s.window.stream != stream);
        self.positions
            .retain(|(o, _), s| o != origin || s.window.stream != stream);
        self.executions
            .retain(|(o, _), s| o != origin || s.window.stream != stream);
        self.previews
            .retain(|(o, _, _), s| o != origin || s.window.stream != stream);
    }
}
impl View {
    /// Publish only after the native events have been applied. No change to
    /// the meaning, sequence or coverage horizon of any of their values.
    pub fn record_keeper_delivery(&mut self, delivery: Delivery) {
        let Delivery {
            origin,
            account,
            report,
        } = delivery;
        match report {
            Report::Summary { asset, summary } => {
                self.keeper_reports
                    .summaries
                    .insert((origin, account, asset), *summary);
            }
            Report::Positions(p) => {
                self.keeper_reports.positions.insert((origin, account), p);
            }
            Report::Executions(e) => {
                self.keeper_reports.executions.insert((origin, account), e);
            }
            Report::Preview(p) => {
                self.keeper_reports
                    .previews
                    .insert((origin, account, p.listing.clone()), *p);
            }
        }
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
    pub fn retire_keeper_stream(&mut self, origin: &str, stream: u64) {
        self.keeper_reports.retire(origin, stream);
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
