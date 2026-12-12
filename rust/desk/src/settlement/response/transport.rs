//! Transfer of a public, prospective depth observation into a risk law.
//! No fills are required. This is K, never Γ. The empirical inequality is
//! for the historical conditional average only. Transport to this decision,
//! selection, latency tails, priority, interference, and keeper delays are
//! separate model assumptions approved by digest BEFORE the current issue.
use super::{persistence::Exposure, Program};
use crate::{execution::ReleaseTrial, settlement::success, Desk};
use exact::num::{Cmp, Q};
use intake::forecast::{number, Manifest};
use proposer::q_to_ratio_string as ratio;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::sha256_bytes;

/// Upper probabilities of violations, for the WHOLE basket, conditional on
/// the deciding information. No assumption of independence between events.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Transfer {
    pub write_ns: u64,
    pub arrival_ns: u64,
    pub issuer_clock_error_ns: u64,
    pub max_age_ns: u64,
    pub drift: String,
    pub late_or_rejected: String,
    pub displacement: String,
    pub unpaid_at_horizon: String,
    /// Upper incremental value lost to carry and displaced opportunities
    /// in the common native unit (on hold, never recycled into spendable cash).
    pub opportunity_cost: String,
}
impl Transfer {
    pub(super) fn check(&self, h: u64) -> Result<(), String> {
        if self.max_age_ns == 0
            || self.issuer_clock_error_ns.checked_add(1_000_000).is_none()
            || self.write_ns == 0
            || self.write_ns > self.arrival_ns
            || self.arrival_ns >= h
            || number(&self.opportunity_cost)?.is_negative()
        {
            return Err("invalid transfer horizon or displacement cost".into());
        }
        self.discount().map(|_| ())
    }
    fn discount(&self) -> Result<Q, String> {
        [
            &self.drift,
            &self.late_or_rejected,
            &self.displacement,
            &self.unpaid_at_horizon,
        ]
        .into_iter()
        .try_fold(Q::zero(), |a, x| {
            let q = number(x)?;
            if q.is_negative() || q.compare(&Q::one()) == Cmp::Greater {
                return Err("invalid conditional violation bound".into());
            }
            Ok(a.add(&q))
        })
    }
}

struct Active {
    exposure: Exposure,
    row: usize,
}
#[derive(Default)]
struct Cohort {
    trials: Vec<ReleaseTrial>,
    pending: Option<Active>,
}
struct Commitment {
    start: u64,
    wall: u64,
    run: u64,
    horizon: u64,
    alpha: Q,
    transfer: Transfer,
    protocol: [u8; 32],
    plan: [u8; 32],
    estimator: [u8; 32],
    arms: BTreeMap<String, ([u8; 32], bool)>,
}
#[derive(Default)]
pub(crate) struct Panel {
    seen: BTreeSet<[u8; 32]>,
    registrations: BTreeMap<[u8; 32], u64>,
    history: BTreeMap<[u8; 32], Cohort>,
    active: BTreeSet<[u8; 32]>,
    issues: BTreeMap<u64, Commitment>,
}
pub(crate) struct Transport {
    pub mass: Q,
    pub horizon: u64,
    pub deadline: u64,
    pub wall_end: u64,
    pub opportunity: Q,
    pub receipt: Value,
    pub alpha: Q,
    pub treatment: [u8; 32],
    pub start: u64,
}
impl Panel {
    pub fn interrupt(&mut self, cut: u64) -> Result<(), String> {
        for id in std::mem::take(&mut self.active) {
            let cohort = self
                .history
                .get_mut(&id)
                .ok_or("missing exposure history")?;
            let open = cohort.pending.take().ok_or("missing exposure trial")?;
            cohort.trials[open.row].observed_at = cut;
        }
        Ok(())
    }
    pub fn step(
        &mut self,
        desk: &Desk,
        run: Option<u64>,
        now: u64,
        wall: u64,
        forecast: Option<([u8; 32], u64)>,
    ) -> Result<(), String> {
        let cut = desk.view().cut_u64();
        for id in std::mem::take(&mut self.active) {
            let cohort = self.history.get_mut(&id).ok_or("missing exposure cohort")?;
            let trial = cohort.pending.as_mut().ok_or("missing open exposure")?;
            if let Some(success) = trial.exposure.observe(desk.view(), now)? {
                let r = &mut cohort.trials[trial.row];
                r.success = success;
                r.observed_at = cut;
                cohort.pending = None;
            } else {
                self.active.insert(id);
            }
        }
        let Some(reference) = forecast else {
            return Ok(());
        };
        if !self.seen.insert(reference.0) {
            return Ok(());
        }
        let store = desk.blob_store();
        let m = Manifest::load(&store, reference)?;
        let Some(obs) = &m.observation else {
            return Ok(());
        };
        let bytes = store
            .get_verified(&obs.plan_sha256)
            .map_err(|e| e.to_string())?;
        let plan = Program::parse(&bytes)?;
        let roles = plan.role_count();
        let Some(design) = plan.responses else {
            return Ok(());
        };
        let Some(transfer) = design.transport else {
            return Ok(());
        };
        transfer.check(design.horizon_ns)?;
        let until = now
            .checked_add(transfer.arrival_ns)
            .ok_or("arrival clock overflow")?;
        let seq = cut.checked_sub(1).ok_or("invalid forecast cut")?;
        let family = m.calibration.as_ref().ok_or("missing calibration family")?;
        // Simultaneous public-survival and realized-treatment tests, divided
        // before observing a single labelled outcome in this plan.
        let count = roles
            .checked_mul(design.baskets.len())
            .and_then(|n| n.checked_mul(2))
            .ok_or("family size overflow")?;
        // Telescope across *all* original registrations, not the plans which
        // look attractive after history has accrued or a verifier was restarted.
        let slot = u64::try_from(self.registrations.len())
            .map_err(|_| "plan count")?
            .checked_add(1)
            .ok_or("plan count")?;
        let rank = *self.registrations.entry(obs.plan_sha256).or_insert(slot);
        let divisor = Q::from_u64(u64::try_from(count).map_err(|_| "population")?)
            .mul(&Q::from_u64(rank))
            .mul(&Q::from_u64(rank.checked_add(1).ok_or("plan count")?));
        let alpha =
            proposer::qmath::q_div(&number(&family.risk)?, &divisor).map_err(|e| e.to_string())?;
        let mut c = Commitment {
            start: now,
            wall,
            run: run.ok_or("no run for transport")?,
            horizon: design.horizon_ns,
            alpha,
            transfer,
            protocol: family.protocol,
            plan: obs.plan_sha256,
            estimator: design.estimator_sha256,
            arms: BTreeMap::new(),
        };
        for b in design.baskets.into_iter().filter(|b| !b.legs.is_empty()) {
            let id = sha256_bytes(
                &serde_json::to_vec(&("displayed depth through arrival", family.protocol, &b.tag))
                    .map_err(|e| e.to_string())?,
            );
            let cohort = self.history.entry(id).or_default();
            if cohort.pending.is_some() {
                c.arms.insert(b.tag, (id, false));
                continue;
            }
            let mut row = ReleaseTrial {
                decision_seq: seq,
                arm: id,
                treatment: c.plan,
                horizon_ns: c.transfer.arrival_ns,
                observed_at: cut,
                success: false,
            };
            let mut covered = false;
            // If the quoted price changed before publication, this trial
            // failed. Do not reprice it and do not delete its denominator.
            if let Ok(legs) = b
                .legs
                .iter()
                .map(|l| l.at(desk.view(), &m.domain))
                .collect::<Result<Vec<_>, _>>()
            {
                if legs.iter().all(|l| {
                    l.book_seq
                        .is_some_and(|s| s < m.cut && m.evidence_seqs.binary_search(&s).is_ok())
                }) && wall < obs.before_ns
                {
                    let exposure = Exposure::start(desk.view(), &legs, now, until)?.with_clock(
                        wall,
                        c.run,
                        Exposure::clock_error(desk.view(), c.run),
                        c.transfer.issuer_clock_error_ns,
                        c.transfer.max_age_ns,
                    );
                    covered = exposure.start_covered();
                    if covered {
                        row.observed_at = u64::MAX;
                        cohort.pending = Some(Active {
                            exposure,
                            row: cohort.trials.len(),
                        });
                        self.active.insert(id);
                    }
                }
            }
            cohort.trials.push(row);
            c.arms.insert(b.tag, (id, covered));
        }
        self.issues.insert(seq, c);
        Ok(())
    }
    pub fn evidence(
        &self,
        seq: u64,
        tag: &str,
        cut: u64,
        run: u64,
        pins: &[[u8; 32]],
    ) -> Result<Transport, String> {
        let c = self
            .issues
            .get(&seq)
            .ok_or("no precommitted public persistence treatment")?;
        if c.run != run {
            return Err("treatment interrupted by restart".into());
        }
        let (id, covered) = c.arms.get(tag).ok_or("missing public arm")?;
        if !covered {
            return Err("uncovered or overlapping arrival trial".into());
        }
        let population = &self
            .history
            .get(id)
            .ok_or("missing public exposures")?
            .trials;
        let end = population.partition_point(|t| t.decision_seq < seq);
        let rows = &population[..end];
        if rows.iter().any(|t| t.observed_at > cut) {
            return Err("unresolved exposure at forecast cut".into());
        }
        let pinned = pins.binary_search(&c.plan).is_ok();
        let alpha = c.alpha.clone();
        let average = success::lower(rows, *id, c.plan, c.transfer.arrival_ns, &alpha)?;
        let mass = average.sub(&c.transfer.discount()?).max(&Q::zero());
        let deadline = c
            .start
            .checked_add(c.transfer.write_ns)
            .ok_or("write overflow")?;
        let wall_end = c
            .wall
            .checked_add(c.transfer.write_ns)
            .ok_or("write wall overflow")?;
        let receipt = json!({"basis":"conditional on public depth, stable selection and explicit transport; not a certified fill","pinned":pinned,"plan":c.plan,"protocol":c.protocol,"estimator":c.estimator,"violations":c.transfer,"alpha":ratio(&alpha),"trials":rows.len(),"covered":rows.iter().filter(|r|r.success).count(),"historical_average_lower":ratio(&average),"completion_lower":ratio(&mass),"start_ns":c.start,"horizon_ns":c.horizon});
        Ok(Transport {
            mass,
            horizon: c.horizon,
            deadline,
            wall_end,
            opportunity: number(&c.transfer.opportunity_cost)?,
            receipt,
            alpha,
            treatment: *id,
            start: c.start,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exogenous_coverage_does_not_require_a_paid_arm() {
        let tag = "complete";
        let mut p = Panel::default();
        let id = [4; 32];
        let plan = [5; 32];
        let transfer = Transfer {
            write_ns: 2,
            arrival_ns: 4,
            issuer_clock_error_ns: 100,
            max_age_ns: 20_000_000,
            drift: "0.01".into(),
            late_or_rejected: "0.02".into(),
            displacement: "0.01".into(),
            unpaid_at_horizon: "0.01".into(),
            opportunity_cost: "0".into(),
        };
        transfer.check(7).unwrap();
        assert!(transfer.check(4).is_err());
        p.issues.insert(
            302,
            Commitment {
                start: 500,
                wall: 600,
                run: 13,
                horizon: 7,
                alpha: number("0.005").unwrap(),
                transfer,
                protocol: [2; 32],
                plan,
                estimator: [1; 32],
                arms: BTreeMap::from([(tag.into(), (id, true))]),
            },
        );
        p.history.entry(id).or_default().trials = (0..100)
            .map(|i| ReleaseTrial {
                decision_seq: i * 3,
                arm: id,
                treatment: plan,
                horizon_ns: 4,
                success: true,
                observed_at: i * 3 + 3,
            })
            .collect();
        let a = p.evidence(302, tag, 300, 13, &[plan]).unwrap();
        assert!(a.mass.sub(&number("0.8").unwrap()).is_positive());
        assert!(a.mass.compare(&number("0.95").unwrap()) == Cmp::Less);
        assert_eq!(a.deadline, 502);
        assert_eq!(a.wall_end, 602);
        assert!(p.evidence(302, tag, 299, 13, &[plan]).is_err());
        assert!(p.evidence(302, tag, 300, 14, &[plan]).is_err());
        p.issues.get_mut(&302).unwrap().transfer.displacement = "1".into();
        assert!(p
            .evidence(302, tag, 300, 13, &[plan])
            .unwrap()
            .mass
            .is_zero());
    }
}
