//! Columns may be split across forecast factors. A single observed value
//! still has to realize them together, including any coincident knots.

use super::shadow::Settlement;
use exact::{
    certificate::UnderlyingDomain,
    num::{Cmp, Q},
    opt::Opt,
    payout::measured::preimage,
};
use std::collections::BTreeSet;
use view::terms::{Fixing, MeasuredAward};

struct Series<'a> {
    fixing: &'a Fixing,
    domain: UnderlyingDomain,
    columns: Vec<(usize, &'a MeasuredAward)>,
}

pub(super) struct Support<'a> {
    claims: &'a [Settlement],
    series: Vec<Series<'a>>,
}

impl<'a> Support<'a> {
    pub(super) fn new(claims: &'a [Settlement]) -> Result<Self, String> {
        let mut series = Vec::<Series>::new();
        for (i, law) in claims.iter().enumerate() {
            let Some(award) = law.measured.as_deref() else {
                continue;
            };
            if let Some(group) = series.iter_mut().find(|s| *s.fixing == award.fixing) {
                if group.domain != award.domain {
                    return Err("conflicting domains for one settlement variable".into());
                }
                group.columns.push((i, award));
            } else {
                series.push(Series {
                    fixing: &award.fixing,
                    domain: award.domain,
                    columns: vec![(i, award)],
                });
            }
        }
        Ok(Self { claims, series })
    }

    pub(super) fn accepts(&self, row: &[Q], allow_review: bool) -> bool {
        self.claims.len() == row.len()
            && self
                .claims
                .iter()
                .zip(row)
                .all(|(s, q)| s.measured.is_some() || s.contains(q))
            && self.series.iter().all(|s| s.accepts(row, allow_review))
    }
}

impl Series<'_> {
    fn accepts(&self, row: &[Q], allow_review: bool) -> bool {
        // An exchange determination can substitute for the award only
        // where this particular listing authorizes that amount.
        let governed = self
            .columns
            .iter()
            .copied()
            .filter(|(i, law)| {
                !(allow_review
                    && law.determination.as_ref().is_some_and(|(lo, hi)| {
                        row[*i].compare(lo) != Cmp::Less && row[*i].compare(hi) != Cmp::Greater
                    }))
            })
            .collect::<Vec<_>>();
        // The same publication may miss some deadlines but meet others.
        // Distinguish just the points at which a further fallback takes effect.
        let mut elapsed = BTreeSet::from([None]);
        if allow_review {
            elapsed.extend(
                governed
                    .iter()
                    .filter_map(|(_, law)| law.delayed.as_ref().map(|(n, _)| Some(*n))),
            );
        }
        elapsed.into_iter().any(|late| {
            let mut legs = Vec::new();
            let mut amounts = Vec::new();
            for &(index, award) in &governed {
                if let Some((days, value)) = &award.delayed {
                    if late >= Some(*days) {
                        if &row[index] != value {
                            return false;
                        }
                        continue;
                    }
                }
                legs.push(award.normal.clone());
                amounts.push(row[index].clone());
            }
            legs.is_empty() || matches!(preimage(self.domain, &legs, &amounts), Opt::Some { .. })
        })
    }
}
