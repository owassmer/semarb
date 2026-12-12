//! Market-relative forecasts. A midpoint is an explicit forecasting hypothesis,
//! not a probability certified by the venue. For a two-point payout the quote
//! identifies a unique implied marginal; a graded quote alone does not.
use crate::Desk;
use exact::num::{Cmp, Sign, Q};
use intake::forecast::{MarketPrior, MarketProjection, Panel};
use latent::{
    projection::{project, Conditioning, Moment},
    JointDomain,
};
use proposer::q_to_ratio_string as ratio;
use std::collections::{BTreeMap, BTreeSet};
use view::scoped_key;

fn err(e: impl std::fmt::Display) -> String {
    e.to_string()
}
fn wire(v: &[Q]) -> Vec<String> {
    v.iter().map(ratio).collect()
}

/// Retain all outcomes. Each axis binds the *same* observation across every
/// occurrence, with a unique public ladder, even under claim/row permutations.
pub(super) fn fit(
    desk: &Desk,
    domain: &JointDomain,
    prior: MarketPrior,
    seqs: &mut BTreeSet<u64>,
) -> Result<(Conditioning, MarketProjection), String> {
    let data = desk.blob_store().get_verified(&prior.sha256).map_err(err)?;
    if u64::try_from(data.len()).map_err(err)? != prior.bytes {
        return Err("panel length".into());
    }
    let panel: Panel = serde_json::from_slice(&data).map_err(err)?;
    let n = domain.claims.len();
    if panel.schema != 1
        || panel.samples.is_empty()
        || prior.anchors.len() != n
        || panel.roles.len() != n
        || panel.roles.iter().collect::<BTreeSet<_>>().len() != n
        || !prior.anchors.iter().map(|a| &a.role).eq(panel.roles.iter())
    {
        return Err("historical role mismatch".into());
    }
    let mut columns = Vec::new();
    let mut moments = Vec::new();
    let mut book_seqs = Vec::new();
    for a in &prior.anchors {
        let column = domain
            .claims
            .iter()
            .position(|claim| scoped_key(claim.id()) == a.claim)
            .ok_or("anchor outside domain")?;
        if columns.contains(&column)
            || a.role.is_empty()
            || desk.view().is_in_maintenance(&a.origin)
        {
            return Err("unusable market anchor".into());
        }
        columns.push(column);
        let book = desk
            .view()
            .book(&a.origin, &domain.claims[column])
            .ok_or("missing full depth")?;
        let (bid, ask) = (
            book.bids.first().ok_or("empty bid")?,
            book.asks.first().ok_or("empty ask")?,
        );
        if bid.price.compare(&ask.price) == Cmp::Greater
            || !bid.qty.is_positive()
            || !ask.qty.is_positive()
        {
            return Err("crossed or zero-size touch".into());
        }
        let first = domain.outcomes.first().ok_or("empty domain")?[column].clone();
        let (lo, hi) = domain
            .outcomes
            .iter()
            .fold((first.clone(), first), |(lo, hi), row| {
                (lo.min(&row[column]), hi.max(&row[column]))
            });
        if domain
            .outcomes
            .iter()
            .any(|r| r[column] != lo && r[column] != hi)
        {
            return Err("a midpoint cannot identify a graded marginal".into());
        }
        let Q::Of {
            sign: Sign::Pos,
            size,
        } = hi.sub(&lo).mul(&Q::from_u64(2))
        else {
            return Err("constant quote coordinate".into());
        };
        let mass = bid
            .price
            .sub(&lo)
            .add(&ask.price.sub(&lo))
            .over(Sign::Pos, &size);
        if mass.is_negative() || mass.compare(&Q::one()) == Cmp::Greater {
            return Err("touch outside implied support".into());
        }
        moments.push(Moment {
            event: domain.outcomes.iter().map(|r| r[column] == hi).collect(),
            mass,
        });
        book_seqs.push(book.cut);
        seqs.insert(book.cut);
        for s in &book.records {
            seqs.insert(super::journal::ordinal(s)?);
        }
    }
    let mut lookup = BTreeMap::new();
    for (i, row) in domain.outcomes.iter().enumerate() {
        let vector = columns.iter().map(|&j| ratio(&row[j])).collect::<Vec<_>>();
        if lookup.insert(vector, i).is_some() {
            return Err(
                "observationally identical outcomes require a conditional assignment model".into(),
            );
        }
    }
    let mut counts = vec![0u64; domain.outcomes.len()];
    let mut ids = BTreeSet::new();
    for (id, vector) in panel.samples {
        if id.is_empty() || !ids.insert(id) || vector.len() != n {
            return Err("ambiguous panel observation".into());
        }
        // Lookup keys are already canonical exact payout strings. A noncanonical
        // or missing grade cannot be a member of this declared domain.
        let i = *lookup
            .get(&vector)
            .ok_or("historical vector outside supplied domain")?;
        counts[i] += 1;
    }
    let fit = Conditioning {
        counts,
        moments,
        sweeps: prior.sweeps,
    };
    let flat = vec![Q::one(); domain.outcomes.len()];
    let stats = MarketProjection {
        book_seqs,
        marginals: fit.moments.iter().map(|m| ratio(&m.mass)).collect(),
        max_entropy: wire(&project(&flat, &fit.moments, fit.sweeps).map_err(err)?),
        pairwise: wire(&fit.pairwise().map_err(err)?),
        empirical: wire(&fit.condition(&flat).map_err(err)?),
        prior,
    };
    Ok((fit, stats))
}
