//! Outcomes observed by a common horizon. One vector per whole decision;
//! no matching on the profitable legs or borrowing another program's fills.
use super::*;
use crate::settlement::response::Basket;
use exact::conservation::sum_postings;

pub(super) struct Recovered {
    pub net: Q,
    pub quantities: Vec<Q>,
    pub unexposed: BTreeSet<usize>,
    pub full: bool,
    pub elapsed_ns: u64,
}

/// Countable coding independent of observed frequencies. Give zero half
/// the coordinate mass. For p/d>0 use half times 1/[p(p+1)d(d+1)]; each
/// series telescopes to one. Products are error budgets, not fill laws.
fn partial_budget(share: &Q, amounts: &[Q]) -> Result<Q, String> {
    use exact::num::{PosQ, Sign};
    let mut divisor = Q::one();
    for amount in amounts {
        divisor = divisor.mul(&Q::from_u64(2));
        if let Q::Of {
            sign: Sign::Pos,
            size,
        } = amount
        {
            for m in [size.numer(), size.denom()] {
                let k = PosQ::whole(m.clone()).to_q();
                divisor = divisor.mul(&k.mul(&k.add(&Q::one())));
            }
        } else if amount.is_negative() {
            return Err("negative realized quantity".into());
        }
    }
    proposer::qmath::q_div(share, &divisor).map_err(|e| e.to_string())
}

impl Feedback {
    /// One usable partial anywhere disables a family-wide zero-recovery
    /// bound. It does not give a different action any recovery credit.
    pub(crate) fn has_partial_before(&self, cut: u64) -> bool {
        self.trials.range(..cut).any(|(id, t)| {
            t.observed_at <= cut
                && !self.retracted(*id, cut)
                && self.recovered.get(id).is_some_and(|r| !r.full)
        })
    }

    /// A family-wide exclusion must not hide a prior complete release.
    /// This is only a pruning guard; it never transfers credit across arms.
    pub(crate) fn has_full_before(&self, cut: u64) -> bool {
        self.trials.range(..cut).any(|(&id, t)| {
            t.observed_at <= cut && t.success && !self.retracted(id, cut)
        })
    }

    /// Direct full-fill AND spendable recovery by the committed horizon.
    /// The denominator is decisions, not orders, attempts, or keeper credits.
    /// Charge each treatment on first appearance, before reading its result:
    /// one public slot can have several successive governing rule revisions.
    pub(crate) fn paid_bound(
        &self,
        arm: [u8; 32],
        treatment: [u8; 32],
        (cut, decision_cut): (u64, u64),
        horizon: u64,
        share: &Q,
    ) -> Result<(Q, Value), String> {
        if decision_cut < cut {
            return Err("decision precedes paid evidence".into());
        }
        let mut seen = BTreeSet::new();
        let mut available = 0;
        let mut n = 0;
        let mut hits = 0;
        let mut overlapping = 0u64;
        let mut retracted = 0u64;
        let mut pending = None;
        let mut registered = false;
        for (&id, t) in self.trials.range(..cut).filter(|(_, t)| t.arm == arm) {
            if t.treatment != treatment {
                if !registered {
                    seen.insert(t.treatment);
                }
                continue;
            }
            registered = true;
            let (start, _) = self.floors.get(&id).ok_or("missing treatment prefix")?;
            if horizon == 0 || t.horizon_ns != horizon || id != t.decision_seq || *start > id
                || t.observed_at <= id {
                return Err("inconsistent paid treatment".into());
            }
            if *start < available {
                overlapping += 1;
                continue;
            }
            if t.observed_at > cut {
                pending = Some(id);
                break;
            }
            available = t.observed_at;
            let recovered = self.recovered.get(&id);
            if recovered.is_some_and(|p| p.elapsed_ns > horizon)
                || recovered.is_some_and(|p| p.full) != t.success {
                return Err("full treatment lacks matching keeper recovery".into());
            }
            n += 1;
            // Freeze the sample at issuance. Newer evidence can withdraw
            // a credit but cannot add a hit or change the denominator.
            let withdrawn = self.retracted(id, decision_cut);
            retracted += u64::from(withdrawn);
            hits += u64::from(t.success && !withdrawn);
        }
        let index = u64::try_from(seen.len()).map_err(|_| "treatment rank")?;
        let k = Q::from_u64(index).add(&Q::one());
        let risk = proposer::qmath::q_div(share, &k.mul(&k.add(&Q::one()))).map_err(|e| e.to_string())?;
        let lower = crate::settlement::success::sparse(n, hits, &risk)?;
        Ok((lower.clone(), json!({"arm":arm,"treatment":treatment,"cut":cut,"horizon_ns":horizon,
            "n":n,"hits":hits,"overlapping":overlapping,"pending":pending,"alpha":ratio(&risk),
            "decision_cut":decision_cut,"retracted":retracted,
            "historical_average_lower":ratio(&lower)})))
    }

    pub(super) fn paths(&self) -> Value {
        json!(self.recovered.iter().map(|(id,r)|json!({"decision":id,"elapsed_ns":r.elapsed_ns,"net":ratio(&r.net),"quantities":r.quantities.iter().map(ratio).collect::<Vec<_>>(),"unexposed_legs":r.unexposed,"retracted_at":self.corrections.get(id)})).collect::<Vec<_>>())
    }

    /// The prospective arm covers all native realizations of the same pinned
    /// program. Price drift, policy selection and term changes are paid for
    /// by its *separate* registered recovery transfer discount. No extrapolation
    /// at all if that premise is absent. The current decision never contributes.
    pub(crate) fn recovery_floors(
        &self,
        arm: [u8; 32],
        action: &Basket,
        (cut, decision_cut): (u64, u64),
        horizon: u64,
        alpha: &Q,
        drift: &Q,
    ) -> Result<Vec<(Vec<Q>, Q)>, String> {
        if decision_cut < cut {
            return Err("decision precedes recovery evidence".into());
        }
        let mut vectors = vec![vec![Q::zero(); action.legs.len()]];
        for path in &action.outcomes {
            if !path.released || !crate::economic::release::final_executions(action, path) {
                continue;
            }
            let v = path
                .fills
                .iter()
                .map(|fills| {
                    sum_postings(&fills.iter().map(|f| f.quantity.clone()).collect::<Vec<_>>())
                })
                .collect::<Vec<_>>();
            if v.iter().zip(&action.legs).all(|(q, l)| q == &l.quantity) || vectors.contains(&v) {
                continue;
            }
            vectors.push(v);
        }
        // Spend half the risk on the predeclared cells. The remaining
        // half covers *every* other exact quantity vector simultaneously,
        // including partitions not seen when the plan was published.
        let half = proposer::qmath::q_div(alpha, &Q::from_u64(2)).map_err(|e| e.to_string())?;
        let declared = vectors.len();
        let share = proposer::qmath::q_div(
            &half,
            &Q::from_u64(u64::try_from(declared).map_err(|_| "path count")?),
        )
        .map_err(|e| e.to_string())?;
        let mut hits = vec![0u64; vectors.len()];
        let mut n = 0;
        let mut available = 0;
        for (&id, t) in self.trials.range(..cut).filter(|(_, t)| t.arm == arm) {
            let (start, _) = self.floors.get(&id).ok_or("missing decision prefix")?;
            if t.horizon_ns != horizon || t.decision_seq != id || *start > id || t.observed_at <= id
            {
                return Err("inconsistent paid recovery panel".into());
            }
            if *start < available {
                continue;
            }
            if t.observed_at > cut {
                break;
            }
            available = t.observed_at;
            n += 1;
            if let Some(r) = self.recovered.get(&id) {
                if r.elapsed_ns > horizon || r.full != t.success {
                    return Err("inconsistent recovery horizon".into());
                }
                if !r.full && !self.retracted(id, decision_cut) {
                    if r.quantities.len() != action.legs.len()
                        || r.quantities
                            .iter()
                            .zip(&action.legs)
                            .any(|(a, l)| a.is_negative() || a.sub(&l.quantity).is_positive())
                    {
                        return Err("keeper quantity outside registered action".into());
                    }
                    if r.quantities
                        .iter()
                        .zip(&action.legs)
                        .all(|(a, l)| a == &l.quantity)
                    {
                        return Err("full quantity classified as partial".into());
                    }
                    if let Some(i) = vectors.iter().position(|v| v == &r.quantities) {
                        hits[i] += 1;
                    } else {
                        vectors.push(r.quantities.clone());
                        hits.push(1);
                    }
                }
            }
        }
        vectors
            .into_iter()
            .zip(hits)
            .enumerate()
            .map(|(i, (v, h))| {
                let risk = if i < declared {
                    share.clone()
                } else {
                    partial_budget(&half, &v)?
                };
                let observed = crate::settlement::success::bound(n, h, &risk)?;
                Ok((v, observed.sub(drift).max(&Q::zero())))
            })
            .collect()
    }
}

#[test]
fn paid_population_includes_failures_and_excludes_future_and_foreign_credit() -> Result<(), String> {
    let mut f = Feedback::default();
    let arm = [1; 32];
    let target = [2; 32];
    let risk = intake::forecast::number("1/20")?;
    let check = |f: &Feedback, cut| f.paid_bound(arm, target, (cut, cut), 90, &risk);
    for (id, start, end, success) in [(2,1,3,false),(5,4,9,true),(8,7,10,true),(12,11,15,false),(18,16,25,true)] {
        f.trials.insert(id, ReleaseTrial {decision_seq:id, observed_at:end, arm,
            treatment:if id==2 {[3;32]} else {target}, horizon_ns:90,success});
        f.floors.insert(id,(start,Q::zero()));
        if success {
            f.recovered.insert(id, Recovered {net:Q::zero(), quantities:vec![Q::one()],
                unexposed:BTreeSet::new(), full:true, elapsed_ns:85});
        }
    }
    assert!(!f.has_full_before(8) && f.has_full_before(9));
    assert!(check(&f, 8)?.0.is_zero());
    let (first, row) = check(&f, 9)?;
    assert!(first.is_positive());
    assert_eq!(row["alpha"], "1/120");
    assert_eq!(row["overlapping"], 1);
    let (after, row) = check(&f, 19)?;
    assert!(first.sub(&after).is_positive());
    assert_eq!(row["n"], 2);
    assert_eq!(row["hits"], 1);
    assert_eq!(row["pending"], 18);
    assert!(f.paid_bound([0;32],target,(25,25),90,&risk)?.0.is_zero());
    assert!(f.paid_bound(arm,target,(25,25),91,&risk).is_err());
    assert!(f.paid_bound(arm,target,(25,24),90,&risk).is_err());
    f.corrections.insert(5, 25);
    assert_eq!(check(&f,25)?.1["hits"], 2);
    assert!(f.posted_net(25).contains_key(&5));
    assert!(!f.posted_net(26).contains_key(&5));
    let (floor, corrected) = f.paid_bound(arm, target, (19,26), 90, &risk)?;
    assert!(floor.is_zero());
    assert_eq!(corrected["retracted"], 1);
    assert_eq!(corrected["hits"], 0);
    assert_eq!(corrected["n"], 2);
    assert_eq!(corrected["overlapping"], 1);
    assert_eq!(corrected["pending"], 18);
    let (floor, next) = check(&f,26)?;
    assert!(floor.is_positive());
    assert_eq!(next["hits"], 1);
    assert_eq!(next["n"], 3);
    f.corrections.insert(8, 26);
    f.corrections.insert(18, 26);
    assert!(f.has_full_before(26) && !f.has_full_before(27));
    f.recovered.remove(&5);
    assert!(check(&f,25).is_err());
    Ok(())
}

#[test]
fn sparse_partial_quantities_are_joint_previsible_and_retractable() -> Result<(), String> {
    use crate::settlement::response::{Leg, Liquidity};
    let price = intake::forecast::number("1/3")?;
    let leg = |name: u8| Leg {
        liquidity: Liquidity::Marketable,
        origin: "ibkr".into(),
        listing: (b"native".to_vec(), vec![name]),
        side: Side::Buy,
        limit: price.clone(),
        quantity: Q::from_u64(2),
        condition: "limit_ioc".into(),
        reduce_only: false,
        book_seq: Some(1),
    };
    let action = Basket {
        tag: "joint".into(),
        legs: vec![leg(1), leg(2)],
        outcomes: vec![],
    };
    let mut f = Feedback::default();
    let arm = [1; 32];
    let alpha = intake::forecast::number("1/20")?;
    let partial = vec![Q::one(), Q::zero()];
    for i in 1..=120 {
        let id = i * 3;
        f.trials.insert(
            id,
            ReleaseTrial {
                decision_seq: id,
                arm,
                treatment: [2; 32],
                horizon_ns: 100,
                observed_at: id + 1,
                success: false,
            },
        );
        f.floors.insert(id, (id - 1, Q::zero()));
        f.recovered.insert(
            id,
            Recovered {
                net: Q::zero(),
                quantities: partial.clone(),
                unexposed: BTreeSet::from([1]),
                full: false,
                elapsed_ns: 90,
            },
        );
    }
    let check = |f: &Feedback, cut| f.recovery_floors(arm, &action, (cut,cut), 100, &alpha, &Q::zero());
    assert!(!f.has_partial_before(3));
    assert!(f.has_partial_before(4));
    f.corrections.insert(3, 4);
    assert!(f.has_partial_before(4));
    assert!(!f.has_partial_before(5));
    f.corrections.remove(&3);
    let at = check(&f, 3)?;
    assert_eq!(at.len(), 1);
    assert!(at[0].1.is_zero());
    let at = check(&f, 362)?;
    assert_eq!(at.len(), 2);
    assert!(at[1].0 == partial);
    assert!(at[0].1.is_zero() && at[1].1.is_positive());
    f.corrections.insert(3, 362);
    assert!(check(&f, 362)? == at);
    let corrected = f.recovery_floors(arm, &action, (362,363), 100, &alpha, &Q::zero())?;
    assert!(corrected == check(&f, 363)?);
    assert!(corrected[1].1.is_positive() && at[1].1.sub(&corrected[1].1).is_positive());
    assert!(f.recovery_floors(arm, &action, (363,362), 100, &alpha, &Q::zero()).is_err());
    Ok(())
}
