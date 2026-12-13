//! Outcomes observed by a common horizon. One vector per whole decision;
//! no matching on the profitable legs or borrowing another program's fills.
use super::*;
use crate::settlement::response::Basket;
use exact::conservation::sum_postings;

pub(super) struct Recovered {
    pub net: Q,
    pub quantities: Vec<Q>,
    pub full: bool,
    pub elapsed_ns: u64,
}

impl Feedback {
    pub(super) fn paths(&self) -> Value {
        json!(self.recovered.iter().map(|(id,r)|json!({"decision":id,"elapsed_ns":r.elapsed_ns,"net":ratio(&r.net),"quantities":r.quantities.iter().map(ratio).collect::<Vec<_>>(),"retracted_at":self.corrections.get(id)})).collect::<Vec<_>>())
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
        let share = proposer::qmath::q_div(
            alpha,
            &Q::from_u64(u64::try_from(vectors.len()).map_err(|_| "path count")?),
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
                    if let Some(i) = vectors.iter().position(|v| v == &r.quantities) {
                        hits[i] += 1;
                    }
                }
            }
        }
        vectors
            .into_iter()
            .zip(hits)
            .map(|(v, h)| {
                let observed = crate::settlement::success::bound(n, h, &share)?;
                Ok((v, observed.sub(drift).max(&Q::zero())))
            })
            .collect()
    }
}
