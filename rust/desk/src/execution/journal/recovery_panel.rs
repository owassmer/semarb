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
                && !self.corrections.get(id).is_some_and(|&at| at < cut)
                && self.recovered.get(id).is_some_and(|r| !r.full)
        })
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
        cut: u64,
        horizon: u64,
        alpha: &Q,
        drift: &Q,
    ) -> Result<Vec<(Vec<Q>, Q)>, String> {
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
            if self.corrections.get(&id).is_some_and(|s| *s < cut) {
                return Err("keeper retracted recovery evidence".into());
            }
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
                if !r.full {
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
    let check = |f: &Feedback, cut| f.recovery_floors(arm, &action, cut, 100, &alpha, &Q::zero());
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
    assert!(check(&f, 362).is_ok());
    assert!(check(&f, 363).is_err());
    Ok(())
}
