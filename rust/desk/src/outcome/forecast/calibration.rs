//! Prospective calibration of the four joint cells. Each listing supplies
//! at most one non-overlapping determination per prospective stratum.
//! The confidence sequence bounds past *average* conditional residuals.
//! A separate, evidence-bound premise limits transport to the next order.
use super::{
    Basis, Digest, EpistemicRecord, Issue, JointRead, Model, Publication, Subject, CELLS,
};
use crate::outcome::credal::source_risk;
use exact::{
    logarithm::log_interval,
    num::{Cmp, PosMag, Q},
    opt::Opt,
};
use intake::{forecast::number, order_wire::format_ratio};
use proposer::qmath::{q_div, q_floor_on_grid, q_outward_pinsker_tv};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::Key;

/// A release may authorize this specific transport hypothesis. Its evidence
/// includes the execution route, horizon, assay, stability and the error of
/// applying average residuals to that intervention. A model cannot declare
/// its own authority. The desk chooses the funding account outside inference.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Design {
    pub model: Model,
    pub registered_through: u64,
    pub evidence_sha256: Digest,
    pub origin: String,
    pub account: Option<String>,
    pub basis: Basis,
    pub horizon_ns: u64,
    pub max_age_ns: u64,
    pub drift: String,
    pub risk_rank: u64,
}

impl Design {
    pub fn validate(&self, tape: Digest) -> Result<(), String> {
        let shift = number(&self.drift)?;
        let same_tape = self.model.tape == tape;
        let cross_tape_causal = !same_tape && self.model.max_maturity_wall_ns.is_some();
        if (!same_tape && !cross_tape_causal)
            || self.evidence_sha256 == [0; 32]
            || self.model.weights_sha256 == [0; 32]
            || (same_tape && self.registered_through < self.model.trained_through)
            || self.origin.is_empty()
            || self.account.as_ref().is_some_and(String::is_empty)
            || self.horizon_ns == 0
            || self.max_age_ns == 0
            || format_ratio(&shift) != self.drift
            || shift.is_negative()
            || shift.compare(&Q::one()) == Cmp::Greater
        {
            return Err("invalid order transport design".into());
        }
        Ok(())
    }

    pub fn covers(&self, issue: &Issue, order: &Subject) -> bool {
        let wall_causal = match (issue.wall_ns, self.model.max_maturity_wall_ns) {
            (Some(w), Some(max_w)) => w > max_w,
            (Some(_), None) | (None, Some(_)) | (None, None) => {
                self.registered_through >= self.model.trained_through
            }
        };
        self.model == issue.model
            && issue.evidence > self.registered_through
            && wall_causal
            && self.origin == order.origin
            && self.horizon_ns == order.horizon_ns
            && self.basis == order.basis
            && issue.missing_sources.iter().all(|&n| n == 0)
    }
}

type Question = (Digest, u64);

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
pub struct Stratum {
    origin: String,
    basis: Basis,
    horizon_ns: u64,
    buy: bool,
    immediate: bool,
    post_only: bool,
    limit: String,
    quantity: String,
    arrival_ns: Option<u64>,
    one_in: u64,
}

impl From<&Subject> for Stratum {
    fn from(q: &Subject) -> Self {
        Self {
            origin: q.origin.clone(),
            basis: q.basis,
            horizon_ns: q.horizon_ns,
            buy: q.buy,
            immediate: q.immediate,
            post_only: q.post_only,
            limit: q.limit.clone(),
            quantity: q.quantity.clone(),
            arrival_ns: q.arrival_ns,
            one_in: q.one_in,
        }
    }
}

fn share(rank: u64) -> Result<Q, String> {
    let one = Q::one();
    let k = Q::from_u64(rank).add(&one);
    q_div(&one, &k.mul(&k.add(&one))).map_err(|e| e.to_string())
}

fn grid() -> PosMag {
    // classified(wire_fact): a binary64 significand contains 53 bits.
    PosMag::from_u64(1u64 << 53).expect("positive grid")
}

#[derive(Default)]
struct Population {
    rank: u64,
    seen: BTreeSet<Key>,
    support: Arc<BTreeSet<Key>>,
    pending: Option<Question>,
    trials: u64,
    hits: [u64; 4],
    unresolved: u64,
    predicted: Option<[Q; 4]>,
    bound: Option<Q>,
    latest: u64,
}

impl Population {
    fn radius(&mut self, plan: &Design) -> Result<Q, String> {
        if let Some(r) = &self.bound {
            return Ok(r.clone());
        }
        let Some(predicted) = &self.predicted else {
            return Ok(Q::one());
        };
        let n = Q::from_u64(self.trials);
        let risk = source_risk(0)
            .mul(&share(plan.risk_rank)?)
            .mul(&share(self.rank)?);
        // Each nontrivial subset and its complement have identical
        // absolute residual. There are (2^4 - 2)/2 distinct tests.
        let pairs = (1u64 << (CELLS.len() - 1)) - 1;
        let numerator = Q::from_u64(2 * pairs).mul(&n).mul(&n.add(&Q::one()));
        let factor = q_div(&numerator, &risk).map_err(|e| e.to_string())?;
        let Opt::Some { value } = log_interval(&factor, 8) else {
            return Err("joint calibration logarithm".into());
        };
        let rho = q_div(&value.upper, &n).map_err(|e| e.to_string())?;
        // An exact outward bound on sqrt(rho/2).
        let width = q_outward_pinsker_tv(&rho, &grid()).map_err(|e| e.to_string())?;
        // Total variation is the sum of positive coordinate residuals.
        // Floor the summed forecast terms, and allow every censored or
        // disputed determination to go to the most adverse cell.
        let mut excess = Q::from_u64(self.unresolved);
        for (hits, forecast) in self.hits.iter().zip(predicted) {
            excess = excess.add(&Q::from_u64(*hits).sub(forecast).max(&Q::zero()));
        }
        let observed = q_div(&excess, &n).map_err(|e| e.to_string())?;
        let radius = observed
            .add(&width)
            .add(&number(&plan.drift)?)
            .min(&Q::one());
        self.bound = Some(radius.clone());
        Ok(radius)
    }

    fn close(
        &mut self,
        id: Question,
        prediction: &[Q; 4],
        hit: Option<usize>,
    ) -> Result<(), String> {
        if self.pending == Some(id) {
            self.pending = None;
            self.trials = self.trials.checked_add(1).ok_or("trial count overflow")?;
            let total = self
                .predicted
                .get_or_insert_with(|| std::array::from_fn(|_| Q::zero()));
            for (sum, p) in total.iter_mut().zip(prediction) {
                *sum = sum.add(&q_floor_on_grid(p, &grid()));
            }
        } else {
            // A genuine correction resolves a previously retracted trial.
            self.unresolved = self
                .unresolved
                .checked_sub(1)
                .ok_or("correction without withdrawal")?;
        }
        match hit {
            Some(k) => self.hits[k] += 1,
            None => self.unresolved += 1,
        }
        self.bound = None;
        Ok(())
    }
}

struct Trial {
    key: Stratum,
    claim: Key,
    at: u64,
    prediction: [Q; 4],
    fill: Option<(Digest, bool)>,
    resolved: bool,
}

#[derive(Default)]
pub struct Calibration {
    cells: BTreeMap<Stratum, Population>,
    selected: BTreeMap<Question, Trial>,
    labels: BTreeMap<Digest, Vec<(Question, usize)>>,
}

// classified(estimated_band): in-distribution Mahalanobis threshold (2.0 normalized sigma) above which K widens monotonically
const MAHA_NOVELTY_THRESHOLD: f64 = 2.0;
// classified(estimated_band): linear TV-margin slope per excess normalized Mahalanobis sigma
const MAHA_NOVELTY_SLOPE: f64 = 0.05;
// classified(estimated_band): maximum Mahalanobis TV contribution before clamping full radius to 1
const MAHA_NOVELTY_CAP: f64 = 0.5;
// classified(measured_machine): rational denominator 10^6 for exact monotone novelty margin quantization
const NOVELTY_SCALE: u64 = 1_000_000;

/// Exact rational monotone TV-radius widening margin from Pillar-6 out-of-support epistemic
/// diagnostics (`ACCEPTANCE.md` §E1). Widens `K` only; never shrinks `K` and never touches `Gamma`.
pub fn epistemic_novelty_margin(epistemic: &EpistemicRecord) -> Result<Q, String> {
    if epistemic.missing_sources > 0 {
        return Ok(Q::one());
    }
    let spread = if epistemic.head_tv_spread.is_finite() {
        f64::from(epistemic.head_tv_spread).clamp(0.0, 1.0)
    } else {
        1.0
    };
    let maha = if epistemic.mahalanobis_z.is_finite() {
        let excess = (f64::from(epistemic.mahalanobis_z) - MAHA_NOVELTY_THRESHOLD).max(0.0);
        (excess * MAHA_NOVELTY_SLOPE).min(MAHA_NOVELTY_CAP)
    } else {
        MAHA_NOVELTY_CAP
    };
    let total = (spread + maha).clamp(0.0, 1.0);
    // Outward ceiling quantization onto 10^-6 rational grid (zero `as` casts).
    let target = total * f64::from(u32::try_from(NOVELTY_SCALE).map_err(|_| "scale")?);
    let mut lo = 0u64;
    let mut hi = NOVELTY_SCALE;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if f64::from(u32::try_from(mid).map_err(|_| "mid")?) < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let denom = PosMag::from_u64(NOVELTY_SCALE).ok_or("positive novelty scale")?;
    Ok(Q::from_u64_ratio(exact::num::Sign::Pos, lo, denom))
}

impl Calibration {
    /// Freeze the bound before enrolling the next trial. Unsupported
    /// interventions remain on the full simplex and cannot earn a sleeve.
    pub fn issue(&mut self, model: Option<&Design>, issue: &Issue) -> Result<JointRead, String> {
        let mut read = issue.read(Q::one())?;
        let ([subject], Some(plan)) = (issue.orders.as_slice(), model) else {
            return Ok(read);
        };
        if !plan.covers(issue, subject) {
            return Ok(read);
        }
        let key = Stratum::from(subject);
        let rank = u64::try_from(self.cells.len()).map_err(|_| "stratum count")?;
        let cell = self.cells.entry(key.clone()).or_insert_with(|| Population {
            rank,
            ..Population::default()
        });
        // A delayed question cannot borrow outcomes that were still in
        // the future at its original observation.
        if issue.evidence < cell.latest {
            return Ok(read);
        }
        read.orders[0].account.clone_from(&plan.account);
        let base_radius = cell.radius(plan)?;
        let novelty = match &issue.epistemic {
            Some(ep) => epistemic_novelty_margin(ep)?,
            None => Q::zero(),
        };
        read.radius = base_radius.add(&novelty).min(&Q::one());
        if cell.pending.is_none() && cell.seen.insert(subject.listing.clone()) {
            let id = (subject.action_id, subject.horizon_ns);
            let mut prediction = std::array::from_fn(|_| Q::zero());
            for (bits, mass) in &read.cells {
                let slot = CELLS
                    .iter()
                    .position(|&b| b == bits[0])
                    .ok_or("unknown joint cell")?;
                prediction[slot] = mass.clone();
            }
            let trial = Trial {
                key,
                claim: subject.listing.clone(),
                at: issue.evidence,
                prediction,
                fill: None,
                resolved: false,
            };
            if self.selected.insert(id, trial).is_some() {
                return Err("repeated calibration identity".into());
            }
            cell.pending = Some(id);
        }
        Ok(read)
    }

    pub(super) fn support(&self, key: &Stratum) -> Result<Arc<BTreeSet<Key>>, String> {
        self.cells
            .get(key)
            .map(|c| Arc::clone(&c.support))
            .ok_or_else(|| "missing calibrated cohort".into())
    }

    pub fn affected(&self, settlement: &Digest) -> BTreeSet<Stratum> {
        self.labels
            .get(settlement)
            .into_iter()
            .flatten()
            .filter_map(|(id, _)| self.selected.get(id).map(|trial| trial.key.clone()))
            .collect()
    }

    /// A withdrawal opens exactly the trial whose award it revoked. Its
    /// execution witness remains immutable when the award is corrected.
    pub fn observe(&mut self, row: &Publication) -> Result<(), String> {
        let (id, fill, hit) = match row {
            Publication::Invalidate { .. } => {
                return Err("a model withdrawal is not an outcome".into())
            }
            Publication::Issue(_) => return Err("enrol a forecast before scoring it".into()),
            Publication::Censored {
                action, horizon_ns, ..
            } => ((*action, *horizon_ns), None, None),
            Publication::Outcome {
                action,
                horizon_ns,
                fill,
                settlement,
                whole,
                paid,
                ..
            } => {
                let k = CELLS
                    .iter()
                    .position(|&b| b == (*whole, *paid))
                    .ok_or("unknown joint cell")?;
                (
                    (*action, *horizon_ns),
                    Some((*fill, *whole)),
                    Some((*settlement, k)),
                )
            }
            Publication::Retract { settlement, .. } => {
                if let Some(entries) = self.labels.remove(settlement) {
                    for (id, k) in entries {
                        let trial = self.selected.get_mut(&id).ok_or("lost joint forecast")?;
                        let cell = self
                            .cells
                            .get_mut(&trial.key)
                            .ok_or("lost calibration stratum")?;
                        cell.hits[k] = cell.hits[k]
                            .checked_sub(1)
                            .ok_or("repeated joint retraction")?;
                        if !Arc::make_mut(&mut cell.support).remove(&trial.claim) {
                            return Err("missing award in calibrated cohort".into());
                        }
                        cell.unresolved += 1;
                        cell.bound = None;
                        if row.evidence() < trial.at {
                            return Err("withdrawal predates settlement".into());
                        }
                        cell.latest = cell.latest.max(row.evidence());
                        trial.at = row.evidence();
                        trial.resolved = false;
                    }
                }
                return Ok(());
            }
        };
        // All questions are scored prospectively. Only trials selected
        // before their labels can affect this confidence sequence.
        let Some(trial) = self.selected.get_mut(&id) else {
            return Ok(());
        };
        if trial.resolved
            || row.evidence() < trial.at
            || trial.fill.is_none() && row.evidence() == trial.at
            || trial.fill.is_some() && trial.fill != fill
        {
            return Err("late, repeated or inconsistent joint label".into());
        }
        let cell = self
            .cells
            .get_mut(&trial.key)
            .ok_or("lost calibration stratum")?;
        cell.close(id, &trial.prediction, hit.map(|(_, k)| k))?;
        trial.resolved = true;
        cell.latest = cell.latest.max(row.evidence());
        trial.at = row.evidence();
        trial.fill = fill;
        if let Some((settlement, k)) = hit {
            if !Arc::make_mut(&mut cell.support).insert(trial.claim.clone()) {
                return Err("duplicate award in calibrated cohort".into());
            }
            self.labels.entry(settlement).or_default().push((id, k));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::forecast::{Issue, Model};

    fn sample_design(model_tape: Digest, trained_through: u64, registered_through: u64, max_wall: Option<u64>) -> Design {
        Design {
            model: Model {
                tape: model_tape,
                trained_through,
                weights_sha256: [0x11; 32],
                prior_sha256: None,
                max_maturity_wall_ns: max_wall,
            },
            registered_through,
            evidence_sha256: [0x22; 32],
            origin: "polymarket-us".into(),
            account: None,
            basis: Basis::Displayed,
            horizon_ns: 60_000_000_000,
            max_age_ns: 10_000_000_000,
            drift: "1/100".into(),
            risk_rank: 0,
        }
    }

    fn sample_subject() -> Subject {
        Subject {
            action_id: [0x33; 32],
            origin: "polymarket-us".into(),
            listing: (b"pmus".to_vec(), b"btc".to_vec()),
            book: 10,
            buy: true,
            immediate: true,
            post_only: false,
            limit: "1/2".into(),
            quantity: "1".into(),
            arrival_ns: Some(5_000_000),
            horizon_ns: 60_000_000_000,
            basis: Basis::Displayed,
            one_in: 1,
            context: None,
        }
    }

    #[test]
    fn cross_tape_design_validation_and_wall_causality() {
        let train_tape = [0xAA; 32];
        let live_tape = [0xBB; 32];
        let max_wall = 1_797_489_432_828_275_174u64;

        // Cross-tape design WITH max_maturity_wall_ns validates even when live registered_through < train cut.
        let cross_ok = sample_design(train_tape, 33_267_376, 0, Some(max_wall));
        assert!(cross_ok.validate(live_tape).is_ok());

        // Cross-tape design WITHOUT max_maturity_wall_ns must be refused.
        let cross_no_wall = sample_design(train_tape, 33_267_376, 0, None);
        assert!(cross_no_wall.validate(live_tape).is_err());

        // Same-tape design still requires registered_through >= trained_through.
        let same_bad = sample_design(train_tape, 100, 50, Some(max_wall));
        assert!(same_bad.validate(train_tape).is_err());

        let subj = sample_subject();
        let make_issue = |wall_ns: Option<u64>| Issue {
            monotonic_ns: 1_000,
            wall_ns,
            evidence: 10,
            chain: [0x44; 32],
            model: cross_ok.model.clone(),
            orders: vec![subj.clone()],
            cells: vec![
                (vec![(true, true)], "1/4".into()),
                (vec![(true, false)], "1/4".into()),
                (vec![(false, true)], "1/4".into()),
                (vec![(false, false)], "1/4".into()),
            ],
            lineage: vec![Vec::new()],
            missing_sources: vec![0],
            epistemic: None,
        };
        assert!(
            cross_ok.covers(&make_issue(Some(max_wall + 1)), &subj),
            "strictly future cross-tape issue must be covered"
        );
        assert!(
            !cross_ok.covers(&make_issue(Some(max_wall)), &subj),
            "overlapping cross-tape wall timestamp must be refused"
        );
        assert!(
            !cross_ok.covers(&make_issue(None), &subj),
            "cross-tape issue without wall timestamp must be refused"
        );
    }
}
