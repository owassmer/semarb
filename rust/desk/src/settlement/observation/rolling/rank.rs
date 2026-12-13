//! Prequential calibration of *whole* settlement vectors. A trial asks
//! whether the unique kth-ranked vector issued before determination came
//! true. Missing ranks, ties and out-of-menu payments do not score. No
//! cash, privately selected basket, ex-post model or marginal labels enter.
use super::*;
use crate::settlement::success;
use exact::{
    num::Cmp,
    unit::{Denominator, Dimension},
};
use intake::forecast::Manifest;

pub(super) fn ordinary_floor(historical: &Q, drift: &Q, eps: &Q) -> Q {
    historical.sub(drift).sub(eps).max(&Q::zero())
}

fn ranking(p: &[Q]) -> Vec<Option<usize>> {
    let mut order = (0..p.len()).collect::<Vec<_>>();
    order.sort_by(|&a, &b| match p[b].compare(&p[a]) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Greater => std::cmp::Ordering::Greater,
        Cmp::Equal => std::cmp::Ordering::Equal,
    });
    order
        .iter()
        .enumerate()
        .map(|(k, &i)| {
            let tie = |j: usize| order.get(j).is_some_and(|&t| p[t] == p[i]);
            (!(k > 0 && tie(k - 1) || tie(k + 1))).then_some(i)
        })
        .collect()
}

/// Journal::step_checked verifies the immediate predecessor against the
/// tape before rederiving a manifest. Follow that same digest chain here,
/// never an operator-selected sample. A trial starts at the first decision
/// after the last full reveal. An unresolved trial blocks credit, not issue.
#[derive(Default)]
pub(super) struct History {
    n: u64,
    hits: std::collections::BTreeMap<usize, u64>,
    pub records: BTreeSet<u64>,
}
impl History {
    pub fn read(
        desk: &Desk,
        schedule: &Schedule,
        id: Ref,
        role: &str,
        mut previous: Option<[u8; 32]>,
    ) -> Result<Self, String> {
        schedule.slot(role)?;
        let mut chain = Vec::new();
        let view = desk.view();
        let mut before = view.cut_u64();
        let mut latest = None;
        while let Some(hash) = previous {
            let bytes = desk
                .blob_store()
                .get_verified(&hash)
                .map_err(|e| e.to_string())?;
            let m: Manifest = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            let o = m
                .observation
                .as_ref()
                .ok_or("missing native rank registration")?;
            let c = m.calibration.as_ref().ok_or("missing rank predecessor")?;
            if (o.plan_sha256, o.plan_bytes) != id
                || o.role != role
                || c.protocol != protocol(&id.0, role)
                || m.cut >= before
                || m.model_training_cut > m.cut
                || latest.is_some_and(|end| o.before_ns >= end)
                || (schedule.native() && o.menu.is_none())
                || o.menu.as_ref().is_some_and(|m| m.residual_grade.is_some())
            {
                return Err("foreign or noncausal joint calibration prefix".into());
            }
            latest = Some(o.before_ns);
            previous = c.previous;
            before = m.cut;
            chain.push(m);
        }
        let mut history = Self::default();
        let mut start = 0;
        'trial: for m in chain.into_iter().rev() {
            // A ticket for immediate exchange carries no payout ranking.
            if m.cut < start || m.domain.factors.is_empty() {
                continue;
            }
            let mut grade = vec![];
            let mut records = BTreeSet::new();
            for factor in &m.domain.factors {
                for claim in &factor.claims {
                    let Some(fix) = view.payout_fixes().get(claim) else {
                        break 'trial;
                    };
                    if fix.disputed {
                        return Err("contested joint calibration outcome".into());
                    }
                    if fix.preliminary {
                        break 'trial;
                    }
                    let Mag::Small { value: seq } = fix.record else {
                        return Err("invalid settlement cut".into());
                    };
                    if seq < m.cut
                        || seq >= view.cut_u64()
                        || !matches!(fix.unit.numerator(), Dimension::Asset{asset} if scoped_key(asset.id())==factor.asset)
                        || !matches!(
                            fix.unit.denominator(),
                            Denominator::Of {
                                dimension: Dimension::Count
                            }
                        )
                    {
                        return Err("wrong time or denomination in rank evidence".into());
                    }
                    records.insert(seq);
                    grade.push(Some((seq, fix.unit.quantity(&fix.value))));
                }
            }
            start = records.last().ok_or("empty rank trial")? + 1;
            history.records.extend(records);
            let observed = m.domain.observed(&grade, view.cut_u64())?;
            let p = m
                .probabilities
                .iter()
                .map(|x| number(x))
                .collect::<Result<Vec<_>, _>>()?;
            if p.len() != m.domain.rows.len() {
                return Err("unmatched native law".into());
            }
            history.record(&p, observed.rows.first().copied());
        }
        Ok(history)
    }
    fn record(&mut self, p: &[Q], observed: Option<usize>) {
        self.n += 1;
        if let Some(k) = observed.and_then(|i| ranking(p).iter().position(|x| *x == Some(i))) {
            *self.hits.entry(k).or_default() += 1;
        }
    }
    /// Every rank gets a disjoint share of the time-uniform error budget.
    /// L bounds the historical conditional average only. Drift is a pinned
    /// *assumption* on transfer to this decision. Even the entire epsilon
    /// mass could have contributed to the observed grade probability.
    pub fn bases(
        &self,
        p: &[Q],
        permitted: &BTreeSet<usize>,
        eps: &Q,
        alpha: &Q,
        drift: &Q,
    ) -> Result<Vec<Vec<Q>>, String> {
        let mut floors = vec![Q::zero(); p.len()];
        let mut free = Q::one().sub(eps);
        for (rank, i) in ranking(p).into_iter().enumerate() {
            let Some(i) = i.filter(|i| permitted.contains(i)) else {
                continue;
            };
            let Some(&hits) = self.hits.get(&rank) else {
                continue;
            };
            let k = Q::from_u64(u64::try_from(rank).map_err(|_| "rank overflow")?).add(&Q::one());
            let budget = divide(alpha, &k.mul(&k.add(&Q::one())))?;
            let historical = success::bound(self.n, hits, &budget)?;
            floors[i] = ordinary_floor(&historical, drift, eps);
            free = free.sub(&floors[i]);
        }
        if free.is_negative() {
            return Err("incompatible simultaneous rank bounds".into());
        }
        permitted
            .iter()
            .map(|&i| {
                let mut row = floors.clone();
                let cell = row.get_mut(i).ok_or("rank outside native domain")?;
                *cell = cell.add(&free);
                Ok(row)
            })
            .collect()
    }
}

#[cfg(test)]
impl Program {
    pub(crate) fn rank_trials(
        &self,
        desk: &Desk,
        role: &str,
        previous: Option<[u8; 32]>,
    ) -> Result<(u64, BTreeSet<u64>), String> {
        let Source::Rolling(p) = &self.source else {
            return Err("not rolling".into());
        };
        let h = History::read(desk, p, self.identity, role, previous)?;
        Ok((h.n, h.records))
    }
}

#[test]
fn rank_floors_preserve_coupling_charge_transfer_and_ignore_ties() -> Result<(), String> {
    // A controlled sequence, not an empirical estimate. Vary the outcome
    // order so credit for the top rank cannot mean credit for column zero.
    let high = number("3/4")?;
    let low = number("1/4")?;
    let p = [low.clone(), high.clone()];
    let reversed = [high, low];
    let mut h = History::default();
    let eps = number("1/20")?;
    let alpha = number("1/40")?;
    let support = BTreeSet::from([0, 1]);
    let bases = |h: &History, p: &[Q], drift: &Q| h.bases(p, &support, &eps, &alpha, drift);
    let prior = bases(&h, &p, &Q::zero())?;
    let tie = [number("1/2")?, number("1/2")?];
    h.record(&tie, Some(0));
    h.record(&p, None);
    assert!(h.hits.is_empty());
    for _ in 0..64 {
        h.record(&p, Some(1));
        h.record(&reversed, Some(0));
    }
    let learned = bases(&h, &p, &Q::zero())?;
    assert!(learned
        .iter()
        .all(|r| r[1].is_positive() && r[0].add(&r[1]).add(&eps) == Q::one()));
    assert!(bases(&h, &reversed, &Q::zero())?
        .iter()
        .all(|r| r[0].is_positive()));
    assert!(bases(&h, &tie, &Q::zero())? == prior);
    assert!(bases(&h, &p, &Q::one())? == prior);
    Ok(())
}
