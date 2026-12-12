//! A correction's issuer time and the desk's first usable cut are independent.
//! A freeze applies to *revisions*, not to the first settlement of a postponed
//! leg. An early decision is neither a payment receipt nor available collateral.
use super::selection::Outcome;
use crate::source_text::PassageText;
use exact::num::{Cmp, Q};
use exact::schema::SourceVersion;
use std::collections::BTreeMap;
use view::Key;

#[derive(Clone, PartialEq, Eq)]
pub enum Status {
    Open,
    Review,
    Voided,
    /// Fractions explicitly determined for the two named sides. A graded
    /// fraction, even zero, remains distinct from a cancellation or review.
    Settled {
        yes: Q,
        no: Q,
    },
}

impl Status {
    pub fn selected(&self, side: Outcome) -> Option<&Q> {
        match self {
            Self::Settled { yes, no } => Some(match side {
                Outcome::Yes => yes,
                Outcome::No => no,
            }),
            Self::Open | Self::Review | Self::Voided => None,
        }
    }
}

/// A lineage belongs to one authority and one subject. A settlement, the
/// parent's processing of a leg, and a credit to a particular holder are
/// different statements even if the issuer publishes them in the same row.
/// Versions compare *only* within that lineage. Validity is half open.
pub struct Revision<T = Status> {
    pub effective_ns: u64,
    pub until_ns: Option<u64>,
    /// Sequence in the same public run as the queried cut. A cut is exclusive.
    pub seq: u64,
    pub evidence: PassageText,
    pub status: T,
    /// The issuer's sequence, not local ingestion order. Concurrent conflicting
    /// records at one version remain alternatives.
    pub version: u64,
    pub correction: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RevisionWindow {
    Original,
    Before(u64),
    Through(u64),
    Continuing,
}

impl RevisionWindow {
    fn admits<T>(self, r: &Revision<T>) -> bool {
        if !r.correction {
            return true;
        }
        match self {
            Self::Original => false,
            Self::Before(t) => r.effective_ns < t,
            Self::Through(t) => r.effective_ns <= t,
            Self::Continuing => true,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Cut {
    pub valid_ns: u64,
    pub before_seq: u64,
}

/// A withdrawal is affirmative evidence, not permission to fall back to
/// the preceding version of the program.
#[derive(Clone, PartialEq, Eq)]
pub enum Mandate {
    Governs(SourceVersion),
    Withdrawn,
}

pub trait Statement: Eq {
    fn validate(&self) -> Result<(), String>;
    fn establishes_basis(&self) -> bool;
}
impl Statement for Status {
    fn validate(&self) -> Result<(), String> {
        if let Self::Settled { yes, no } = self {
            if [yes, no]
                .iter()
                .any(|v| v.is_negative() || v.compare(&Q::one()) == Cmp::Greater)
            {
                return Err("settlement outside normalized domain".into());
            }
        }
        Ok(())
    }
    fn establishes_basis(&self) -> bool {
        matches!(self, Self::Settled { .. } | Self::Voided)
    }
}
impl Statement for Mandate {
    fn validate(&self) -> Result<(), String> {
        if let Self::Governs(v) = self {
            if v.source.id().registry().is_empty() || v.source.id().code().is_empty() {
                return Err("unaddressed authority".into());
            }
        }
        Ok(())
    }
    fn establishes_basis(&self) -> bool {
        matches!(self, Self::Governs(_))
    }
}

pub struct History<T = Status> {
    rows: BTreeMap<Key, BTreeMap<u64, Vec<Revision<T>>>>,
}
impl<T> Default for History<T> {
    fn default() -> Self {
        Self {
            rows: BTreeMap::new(),
        }
    }
}
impl<T: Statement> History<T> {
    pub fn insert(&mut self, market: Key, record: Revision<T>) -> Result<(), String> {
        if market.0.is_empty()
            || market.1.is_empty()
            || record
                .until_ns
                .is_some_and(|end| end <= record.effective_ns)
        {
            return Err("empty subject or validity interval".into());
        }
        record.status.validate()?;
        let entries = self
            .rows
            .entry(market)
            .or_default()
            .entry(record.version)
            .or_default();
        if let Some(old) = entries.iter_mut().find(|p| p.evidence == record.evidence) {
            if old.status != record.status
                || old.effective_ns != record.effective_ns
                || old.until_ns != record.until_ns
                || old.correction != record.correction
            {
                return Err("conflicting interpretation of identical evidence".into());
            }
            old.seq = old.seq.min(record.seq);
            return Ok(());
        }
        let id = crate::prefill::address(&record.evidence)
            .map_err(|e| e.to_string())?
            .to_string();
        let mut pos = 0;
        for prior in &*entries {
            let key = crate::prefill::address(&prior.evidence)
                .map_err(|e| e.to_string())?
                .to_string();
            if key >= id {
                break;
            }
            pos += 1;
        }
        entries.insert(pos, record);
        Ok(())
    }
    /// No record is not evidence for an open leg. Open, void and review each
    /// need a positive statement from the source at the requested cut.
    pub fn at(
        &self,
        subject: &Key,
        cut: Cut,
        window: RevisionWindow,
    ) -> Result<Vec<&Revision<T>>, String> {
        let history = self
            .rows
            .get(subject)
            .ok_or("missing constituent history")?;
        let mut chosen = Vec::new();
        let mut original = false;
        for records in history.values() {
            let mut establishes = false;
            let mut replaced = false;
            for r in records {
                if r.effective_ns > cut.valid_ns || r.seq >= cut.before_seq || !window.admits(r) {
                    continue;
                }
                if r.correction && !original {
                    return Err("correction without prior determination".into());
                }
                establishes |= !r.correction && r.status.establishes_basis();
                if r.until_ns.is_some_and(|end| end <= cut.valid_ns) {
                    continue;
                }
                if !replaced {
                    chosen.clear();
                    replaced = true;
                }
                chosen.push(r);
            }
            original |= establishes;
        }
        if chosen.is_empty() {
            return Err("no public evidence at requested cut".into());
        }
        Ok(chosen)
    }
}
