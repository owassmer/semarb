//! Transfer of a public, prospective depth observation into a risk law.
//! No fills are required. This is K, never Γ. The empirical inequality is
//! for the historical conditional average only. Transport to this decision,
//! selection, latency tails, priority, interference, and keeper delays are
//! separate model assumptions approved by digest BEFORE the current issue.
use super::{persistence::Exposure, Leg, Liquidity, Program, Responses};
use crate::settlement::arm::Instruction;
use crate::{execution::ReleaseTrial, settlement::success, Desk};
use exact::num::{Cmp, Q};
use intake::forecast::{number, Manifest};
use proposer::q_to_ratio_string as ratio;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use tape::blob::sha256_bytes;
mod corroboration;
mod sizes;
use corroboration::Corroboration;

/// For feeds without a publisher sequence or sending timestamp, a separate
/// bound on the probability of delayed, reordered or omitted updates for the
/// entire intervention. Never substitute this for a broken sequence.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ReceiptClock {
    pub origins: BTreeSet<String>,
    pub max_lag_ns: u64,
    pub violation: String,
}

/// Upper probabilities of violations, for the WHOLE basket, conditional on
/// the deciding information. No assumption of independence between events.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Transfer {
    pub write_ns: u64,
    pub arrival_ns: u64,
    pub issuer_clock_error_ns: u64,
    pub max_age_ns: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) receipt_clock: Option<ReceiptClock>,
    #[serde(skip_serializing_if = "Option::is_none")]
    corroboration: Option<Corroboration>,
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
        if let Some(clock) = &self.receipt_clock {
            if clock.origins.is_empty()
                || clock.origins.iter().any(String::is_empty)
                || clock.max_lag_ns == 0
                || clock.max_lag_ns > self.max_age_ns
                || !number(&clock.violation)?.is_positive()
                || self
                    .arrival_ns
                    .checked_add(clock.max_lag_ns)
                    .is_none_or(|end| end >= h)
            {
                return Err("invalid ordered delivery bound".into());
            }
        }
        if let Some(c) = &self.corroboration {
            c.check(self, h)?;
        }
        self.discount().map(|_| ())
    }
    pub(crate) fn discount(&self) -> Result<Q, String> {
        [
            &self.drift,
            &self.late_or_rejected,
            &self.displacement,
            &self.unpaid_at_horizon,
        ]
        .into_iter()
        .chain(self.receipt_clock.iter().map(|c| &c.violation))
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
    retained: BTreeMap<u64, Q>,
    pending: Option<Active>,
}
struct Arm {
    id: [u8; 32],
    weight: Q,
    observation_ns: u64,
    // The binder must reproduce both the price and the public event on
    // the exact archived issue. Failed starts stay in the denominator.
    binding: Result<Vec<(Instruction, Liquidity)>, String>,
}
fn instructions(legs: &[Leg]) -> Vec<(Instruction, Liquidity)> {
    legs.iter()
        .map(|l| (Instruction::from(l), l.liquidity))
        .collect()
}
pub(super) fn sized_tag(legs: &[(String, String)]) -> Result<String, String> {
    if legs.is_empty() {
        return Err("empty native sweep".into());
    }
    let mut seen = BTreeSet::new();
    for (tag, raw) in legs {
        let quantity = number(raw)?;
        if tag.is_empty()
            || !seen.insert(tag)
            || !quantity.is_positive()
            || ratio(&quantity) != *raw
        {
            return Err("invalid native sweep shape".into());
        }
    }
    Ok(format!(
        "sized:{}",
        serde_json::to_string(legs).map_err(|e| e.to_string())?
    ))
}
pub(super) fn joint_tag(tags: &[String]) -> Result<String, String> {
    Ok(format!(
        "joint:{}",
        serde_json::to_string(tags).map_err(|e| e.to_string())?
    ))
}
type Incidence = BTreeMap<String, (String, view::Key)>;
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
    arms: BTreeMap<String, Arm>,
    native: Option<Incidence>,
    sweep: bool,
}
#[derive(Default)]
pub(crate) struct Panel {
    seen: BTreeSet<[u8; 32]>,
    registrations: BTreeMap<[u8; 32], u64>,
    shapes: BTreeMap<[u8; 32], BTreeMap<[u8; 32], u64>>,
    history: BTreeMap<[u8; 32], Cohort>,
    active: BTreeSet<[u8; 32]>,
    issues: BTreeMap<u64, Commitment>,
}
pub(crate) struct Transport {
    pub mass: Q,
    pub horizon: u64,
    pub deadline: u64,
    pub wall_end: u64,
    pub receipt: Value,
    pub alpha: Q,
    pub treatment: [u8; 32],
    pub start: u64,
}
impl Panel {
    pub(crate) fn crosses_lease(
        &self,
        seq: u64,
        now: tape::clock::Stamp,
        through: tape::clock::Stamp,
        uncertainty: u64,
    ) -> bool {
        self.issues.get(&seq).is_some_and(|c| {
            let crosses = |a: u64, b: u64, end: Option<u64>| {
                end.is_none_or(|deadline| a < deadline && deadline <= b)
            };
            crosses(
                now.monotonic_ns,
                through.monotonic_ns,
                c.start.checked_add(c.transfer.write_ns),
            ) || through
                .wall_ns
                .checked_add(uncertainty)
                .is_none_or(|latest| {
                    crosses(now.wall_ns, latest, c.wall.checked_add(c.transfer.write_ns))
                })
        })
    }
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
        out: &intake::FoldOutcome,
    ) -> Result<(), String> {
        let cut = desk.view().cut_u64();
        for id in std::mem::take(&mut self.active) {
            let cohort = self.history.get_mut(&id).ok_or("missing exposure cohort")?;
            let trial = cohort.pending.as_mut().ok_or("missing open exposure")?;
            if let Some(success) = trial.exposure.receipt(desk.view(), now, out)? {
                let r = &mut cohort.trials[trial.row];
                r.success = match trial.exposure.retained_size() {
                    Some((original, survived)) => {
                        cohort.retained.insert(r.decision_seq, survived.clone());
                        survived.compare(original) != Cmp::Less
                    }
                    None => success,
                };
                r.observed_at = cut;
                cohort.pending = None;
            } else {
                self.active.insert(id);
            }
        }
        let Some(reference) = out.forecast_receipt else {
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
        let native = plan.native_menu();
        let sweep = plan.sweep();
        let Some(design) = plan.responses(obs, &m.domain)? else {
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
            .checked_mul(if obs.menu.is_some() {
                1
            } else {
                design.baskets.len()
            })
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
        // Half for explicit ranks and half for all subsets. Distinct
        // singleton ranks have weights 1/(k(k+1)) summing to <=1, so the
        // sum of products over nonempty subsets of size >=2 is <=e-2<1.
        let alpha = if native {
            proposer::qmath::q_div(&alpha, &Q::from_u64(2)).map_err(|e| e.to_string())?
        } else {
            alpha
        };
        let mut c = Commitment {
            native: native.then(Incidence::new),
            sweep,
            start: now,
            wall,
            run: run.ok_or("no run for transport")?,
            horizon: design.horizon_ns,
            // The other half of a sweep plan pays for the countable
            // family of sub-maximum quantities, in sizes.rs.
            alpha: if sweep {
                proposer::qmath::q_div(&alpha, &Q::from_u64(2)).map_err(|e| e.to_string())?
            } else {
                alpha
            },
            transfer,
            protocol: family.protocol,
            plan: obs.plan_sha256,
            estimator: design.estimator_sha256,
            arms: BTreeMap::new(),
        };
        for b in design.baskets.into_iter().filter(|b| !b.legs.is_empty()) {
            let observation_ns = b
                .legs
                .iter()
                .filter_map(|l| l.rest_until_ns)
                .fold(c.transfer.observation_ns(), u64::max);
            let id = sha256_bytes(
                &serde_json::to_vec(&(
                    "order opportunity v2",
                    family.protocol,
                    &b.tag,
                    observation_ns,
                ))
                .map_err(|e| e.to_string())?,
            );
            let id = if sweep {
                sha256_bytes(
                    &serde_json::to_vec(&(
                        "native sweep",
                        id,
                        &m.domain,
                        b.legs
                            .iter()
                            .map(|l| (l.claim, &l.limit, &l.quantity))
                            .collect::<Vec<_>>(),
                    ))
                    .map_err(|e| e.to_string())?,
                )
            } else {
                c.transfer.trial_id(id, &b.legs, &m)?
            };
            // Charge each new rank/shape once before it produces a label.
            // Sum 1/[k(k+1)] over all first appearances is one, even if
            // tomorrow's menu contains a different number of alternatives.
            let weight = if obs.menu.is_some() {
                let shapes = self.shapes.entry(c.plan).or_default();
                let next = u64::try_from(shapes.len())
                    .map_err(|_| "arm index overflow")?
                    .checked_add(1)
                    .ok_or("arm index overflow")?;
                let k = Q::from_u64(*shapes.entry(id).or_insert(next));
                proposer::qmath::q_div(&Q::one(), &k.mul(&k.add(&Q::one())))
                    .map_err(|e| e.to_string())?
            } else {
                Q::one()
            };
            let cohort = self.history.entry(id).or_default();
            let binding = if cohort.pending.is_some() {
                Err("overlapping opportunity window".into())
            } else {
                let mut row = ReleaseTrial {
                    decision_seq: seq,
                    arm: id,
                    treatment: c.plan,
                    horizon_ns: observation_ns,
                    observed_at: cut,
                    success: false,
                };
                let start = b
                    .bind(desk.view(), &m.domain, Some(&c.transfer), c.horizon)
                    .and_then(|legs| {
                        if !legs.iter().all(|l| {
                            l.book_seq.is_some_and(|s| {
                                s < m.cut && m.evidence_seqs.binary_search(&s).is_ok()
                            })
                        }) || wall >= obs.before_ns
                        {
                            return Err("book changed before publication or issue expired".into());
                        }
                        let exposure = Exposure::start_bound(
                            desk.view(),
                            &legs,
                            now,
                            until,
                            c.transfer.receipt_clock.as_ref(),
                        )?
                        .with_clock(
                            wall,
                            c.run,
                            Exposure::clock_error(desk.view(), c.run),
                            c.transfer.issuer_clock_error_ns,
                            c.transfer.max_age_ns,
                        );
                        let mut exposure = match &c.transfer.corroboration {
                            Some(w) => exposure.require_print(w.matched_by_ns, w.allow_unsigned)?,
                            None => exposure,
                        };
                        if !exposure.start_covered() {
                            return Err(
                                "no fresh sequenced opportunity at the issued limits".into()
                            );
                        }
                        if sweep && legs.len() == 1 {
                            exposure.track_sizes()?;
                        }
                        row.observed_at = u64::MAX;
                        cohort.pending = Some(Active {
                            exposure,
                            row: cohort.trials.len(),
                        });
                        self.active.insert(id);
                        Ok(instructions(&legs))
                    });
                cohort.trials.push(row);
                start
            };
            if let (Some(incidence), Ok(rows)) = (&mut c.native, &binding) {
                if let [(instruction, Liquidity::Marketable)] = rows.as_slice() {
                    use exact::name::{Agreement, Scoped};
                    let key = &instruction.listing;
                    let view = desk.view();
                    let id = Agreement::of(Scoped::of(&key.0, &key.1));
                    let book = view
                        .execution_book(
                            &instruction.origin,
                            &id,
                            &view.current_utc().ok_or("missing exposure clock")?,
                        )
                        .ok_or("missing exposure book")?;
                    incidence.insert(
                        b.tag.clone(),
                        (
                            instruction.origin.clone(),
                            view::scoped_key(book.authority.listing.id()),
                        ),
                    );
                }
            }
            if c.arms
                .insert(
                    b.tag,
                    Arm {
                        id,
                        weight,
                        observation_ns,
                        binding,
                    },
                )
                .is_some()
            {
                return Err("duplicate observation tag".into());
            }
        }
        self.issues.insert(seq, c);
        Ok(())
    }
    pub fn evidence(
        &self,
        r: &Responses<'_>,
        index: usize,
        run: u64,
        pins: &[[u8; 32]],
    ) -> Result<Transport, String> {
        let issue = r.assessment().issue();
        let action = r.actions().get(index).ok_or("missing issued action")?;
        let c = self
            .issues
            .get(&issue.seq)
            .ok_or("no precommitted public execution evidence")?;
        if c.plan
            != issue
                .manifest
                .observation
                .as_ref()
                .ok_or("no observation")?
                .plan_sha256
            || c.horizon != r.horizon_ns
        {
            return Err("foreign execution plan or clock".into());
        }
        if let Some(w) = &c.transfer.corroboration {
            w.verify(r.assessment().view(), &action.legs, c.wall, c.horizon)?;
        }
        if let Some(("sized", tags)) = action.tag.split_once(':') {
            return self.sized(c, r, index, run, pins, tags);
        }
        if let Some(("joint", tags)) = action.tag.split_once(':').filter(|_| c.native.is_some()) {
            let labels: Vec<String> = serde_json::from_str(tags).map_err(|e| e.to_string())?;
            if labels.len() < 2
                || labels.len() != action.legs.len()
                || joint_tag(&labels)? != action.tag
            {
                return Err("invalid native portfolio shape".into());
            }
            if c.run != run {
                return Err("joint evidence interrupted by restart".into());
            }
            let mut weight = Q::one();
            let mut books = BTreeSet::new();
            for (tag, leg) in labels.iter().zip(&action.legs) {
                let arm = c.arms.get(tag).ok_or("unregistered native constituent")?;
                let book = c
                    .native
                    .as_ref()
                    .and_then(|m| m.get(tag))
                    .ok_or("unobserved native constituent")?;
                if !books.insert(book)
                    || arm.observation_ns != c.transfer.observation_ns()
                    || arm.binding.as_ref().map_err(Clone::clone)?
                        != &instructions(std::slice::from_ref(leg))
                {
                    return Err("foreign or overlapping joint exposure".into());
                }
                weight = weight.mul(&arm.weight);
            }
            let id = sha256_bytes(
                &serde_json::to_vec(&(
                    "joint marketability",
                    c.protocol,
                    &action.tag,
                    c.transfer.observation_ns(),
                ))
                .map_err(|e| e.to_string())?,
            );
            let id = if c.transfer.corroboration.is_some() {
                let constituents = labels.iter().map(|l| c.arms[l].id).collect::<Vec<_>>();
                sha256_bytes(&serde_json::to_vec(&(id, constituents)).map_err(|e| e.to_string())?)
            } else {
                id
            };
            let trials = self.joint_trials(issue.seq, &labels, c, id)?;
            let rules = action.legs.iter().map(|l| &l.liquidity).collect();
            return c.price(
                &trials,
                issue.manifest.cut,
                pins,
                Sample {
                    id: &id,
                    weight: &weight,
                    observation_ns: &c.transfer.observation_ns(),
                    rules,
                },
            );
        }
        let arm = c.arms.get(&action.tag).ok_or("unbound tag")?;
        if arm.binding.as_ref().map_err(Clone::clone)? != &instructions(&action.legs) {
            return Err("order or evidence rule differs from issuance".into());
        }
        self.estimate(issue.seq, &action.tag, issue.manifest.cut, run, pins)
    }
    fn estimate(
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
        let Arm {
            id,
            weight,
            binding,
            observation_ns,
        } = c.arms.get(tag).ok_or("missing public arm")?;
        let rules = binding
            .as_ref()
            .map_err(Clone::clone)?
            .iter()
            .map(|(_, rule)| rule)
            .collect::<Vec<_>>();
        let population = &self
            .history
            .get(id)
            .ok_or("missing public exposures")?
            .trials;
        let end = population.partition_point(|t| t.decision_seq < seq);
        let rows = &population[..end];
        c.price(
            rows,
            cut,
            pins,
            Sample {
                id,
                weight,
                observation_ns,
                rules,
            },
        )
    }

    /// Joint survival is an intersection on *one* prospectively observed
    /// receipt interval. Never multiply probabilities. An unobservable start
    /// is a failure, not a reason to remove that trial. Distinct physical
    /// books have disjoint demands, hence the conjunction is sufficient.
    fn joint_trials(
        &self,
        seq: u64,
        labels: &[String],
        current: &Commitment,
        id: [u8; 32],
    ) -> Result<Vec<ReleaseTrial>, String> {
        self.intersection(seq, labels, current, id, None)
    }
    fn intersection(
        &self,
        seq: u64,
        labels: &[String],
        current: &Commitment,
        id: [u8; 32],
        sizes: Option<&BTreeMap<String, Q>>,
    ) -> Result<Vec<ReleaseTrial>, String> {
        let mut rows = Vec::new();
        for (&at, c) in self.issues.range(..seq) {
            if c.plan != current.plan
                || c.protocol != current.protocol
                || !labels.iter().all(|l| {
                    c.arms.get(l).is_some_and(|a| {
                        (!current.sweep && current.transfer.corroboration.is_none())
                            || current.arms.get(l).is_some_and(|b| a.id == b.id)
                    })
                })
            {
                continue;
            }
            let incidence = c
                .native
                .as_ref()
                .ok_or("unregistered historical exposure family")?;
            let mut row = ReleaseTrial {
                decision_seq: at,
                arm: id,
                treatment: c.plan,
                horizon_ns: c.transfer.observation_ns(),
                observed_at: at.checked_add(1).ok_or("invalid observation cut")?,
                success: true,
            };
            let mut used = BTreeSet::new();
            for label in labels {
                let arm = &c.arms[label];
                if !incidence.get(label).is_some_and(|b| used.insert(b)) || arm.binding.is_err() {
                    row.success = false;
                    continue;
                }
                let trials = &self
                    .history
                    .get(&arm.id)
                    .ok_or("missing native exposures")?
                    .trials;
                let t = &trials[trials
                    .binary_search_by_key(&at, |v| v.decision_seq)
                    .map_err(|_| "missing same-cut trial")?];
                if t.arm != arm.id || t.treatment != c.plan || t.horizon_ns != row.horizon_ns {
                    return Err("mismatched joint observation".into());
                }
                row.success &= match sizes {
                    None => t.success,
                    Some(q) => self.history[&arm.id]
                        .retained
                        .get(&at)
                        .is_some_and(|n| n.compare(&q[label]) != Cmp::Less),
                };
                row.observed_at = row.observed_at.max(t.observed_at);
            }
            rows.push(row);
        }
        Ok(rows)
    }
}
struct Sample<'a> {
    id: &'a [u8; 32],
    weight: &'a Q,
    observation_ns: &'a u64,
    rules: Vec<&'a Liquidity>,
}
impl Commitment {
    fn price(
        &self,
        rows: &[ReleaseTrial],
        cut: u64,
        pins: &[[u8; 32]],
        sample: Sample<'_>,
    ) -> Result<Transport, String> {
        let c = self;
        let Sample {
            id,
            weight,
            observation_ns,
            rules,
        } = sample;
        if rows.iter().any(|t| t.observed_at > cut) {
            return Err("unresolved exposure at forecast cut".into());
        }
        let pinned = pins.binary_search(&c.plan).is_ok();
        let alpha = c.alpha.mul(weight);
        let average = success::lower(rows, *id, c.plan, *observation_ns, &alpha)?;
        // Frechet lower bound on the intersection, not an independence
        // product. Corroborated transfers need a precommitted policy pin.
        let mass = if c.transfer.corroboration.is_some() && !pinned {
            Q::zero()
        } else {
            average.sub(&c.transfer.discount()?).max(&Q::zero())
        };
        let deadline = c
            .start
            .checked_add(c.transfer.write_ns)
            .ok_or("write overflow")?;
        let wall_end = c
            .wall
            .checked_add(c.transfer.write_ns)
            .ok_or("write wall overflow")?;
        let mut receipt = json!({"basis":"conditional on the ordered public execution event and explicit transfer; not a certified fill","liquidity":rules,"observation_ns":observation_ns,"pinned":pinned,"plan":c.plan,"protocol":c.protocol,"estimator":c.estimator,"violations":c.transfer,"alpha":ratio(&alpha),"trials":rows.len(),"covered":rows.iter().filter(|r|r.success).count(),"historical_average_lower":ratio(&average),"completion_lower":ratio(&mass),"start_ns":c.start,"horizon_ns":c.horizon});
        if let Some(proof) = &c.transfer.corroboration {
            receipt["witness"] = json!({
                "event":"whole physical depth through arrival and compatible external print on every ladder",
                "unsigned_permitted":proof.allow_unsigned,
                "through_ns":proof.matched_by_ns,
                "eligible_arm":id,
                "tail_budget":ratio(&c.transfer.discount()?),
                "model_status":if pinned {"pinned conditional assumptions"} else {"unapproved; no mass"},
                "customer_release_observed":false
            });
        }
        Ok(Transport {
            mass,
            horizon: c.horizon,
            deadline,
            wall_end,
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
            receipt_clock: None,
            corroboration: None,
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
                native: None,
                sweep: false,
                arms: BTreeMap::from([(
                    tag.into(),
                    Arm {
                        id,
                        observation_ns: 4,
                        weight: Q::one(),
                        binding: Ok(Vec::new()),
                    },
                )]),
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
        let a = p.estimate(302, tag, 300, 13, &[plan]).unwrap();
        assert!(a.mass.sub(&number("0.8").unwrap()).is_positive());
        assert!(a.mass.compare(&number("0.95").unwrap()) == Cmp::Less);
        assert_eq!(a.deadline, 502);
        assert_eq!(a.wall_end, 602);
        assert!(p.estimate(302, tag, 299, 13, &[plan]).is_err());
        assert!(p.estimate(302, tag, 300, 14, &[plan]).is_err());
        // A new opt-in treatment has a separate trial population. Even
        // after all 100 corroborated successes, the pin and the explicit
        // violation budgets are necessary. No existing stake was borrowed.
        let reference = intake::forecast::SourceVersion {
            registry: b"control".to_vec(),
            code: b"terms".to_vec(),
            sha256: [7; 32],
            seq: 1,
        };
        let c = p.issues.get_mut(&302).unwrap();
        c.transfer.corroboration = Some(Corroboration {
            matched_by_ns: 5,
            allow_unsigned: false,
            terms: BTreeMap::from([(
                "control".into(),
                corroboration::Premises {
                    execution: reference.clone(),
                    release: reference,
                    release_lag_ns: 1,
                },
            )]),
        });
        c.transfer.check(7).unwrap();
        c.arms.get_mut(tag).unwrap().observation_ns = 5;
        assert!(p
            .estimate(302, tag, 300, 13, &[plan])
            .unwrap()
            .mass
            .is_zero());
        let history = p.history.get_mut(&id).unwrap();
        history.trials = history
            .trials
            .iter()
            .map(|row| ReleaseTrial {
                horizon_ns: 5,
                arm: id,
                treatment: plan,
                success: true,
                decision_seq: row.decision_seq,
                observed_at: row.observed_at,
            })
            .collect();
        assert!(p.estimate(302, tag, 300, 13, &[]).unwrap().mass.is_zero());
        let matched = p.estimate(302, tag, 300, 13, &[plan]).unwrap();
        assert!(matched.mass == a.mass);
        assert_eq!(matched.receipt["witness"]["through_ns"], 5);
        p.issues.get_mut(&302).unwrap().transfer.displacement = "1".into();
        assert!(p
            .estimate(302, tag, 300, 13, &[plan])
            .unwrap()
            .mass
            .is_zero());
    }
}
