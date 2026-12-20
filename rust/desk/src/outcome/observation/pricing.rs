//! Bind the published statistic separately from the contractual payout. A declared strike
//! supplies the payout even when the reader learned only what quantity the issuer reports.
use super::{
    evaluate_claim_regions, ClaimRegions, LinearPayoff, LoweredClaim, Refusal, Resolution,
    WallAuthority,
};
use exact::certificate::UnderlyingDomain;
use exact::num::{Cmp, Q};
use view::terms::{Fixing, MeasuredAward, PaysOn};
use view::{scoped_key, Key};

pub(super) struct Pricing<'a> {
    pub fixing: &'a Fixing,
    pub regions: ClaimRegions,
    pub authorities: Vec<&'a WallAuthority>,
}

pub(super) fn bind<'a>(
    listing: &Key,
    measured: Option<&'a MeasuredAward>,
    readings: &[&'a LoweredClaim],
) -> Result<Pricing<'a>, Refusal> {
    let mut authorities = Vec::new();
    let mut fixing = None;
    if let Some(award) = measured {
        match &award.pays_on {
            PaysOn::Observation(term) => fixing = Some(term),
            PaysOn::Determination(id) => {
                if scoped_key(id.id()) != *listing {
                    return Err("observation: determination belongs to a different listing");
                }
            }
        }
    }
    if fixing.is_none() {
        for reading in readings.iter().filter_map(|c| c.observation_term.as_ref()) {
            if fixing.is_some_and(|other| other != &reading.fixing) {
                return Err("observation: conflicting readings of one listing's fixing");
            }
            fixing = Some(&reading.fixing);
            let authority = reading
                .basis
                .as_ref()
                .ok_or("observation: no evidence for fixing")?;
            if !authorities.contains(&authority) {
                authorities.push(authority);
            }
        }
    }
    let fixing = fixing.ok_or("observation: issuer determination has no identified fixing")?;
    let regions = match measured {
        Some(award) => declared(award)?,
        None => {
            let [claim] = readings else {
                return Err("observation: no unique governing payout program set");
            };
            let basis = claim
                .basis
                .as_ref()
                .ok_or("observation: no evidence for payout program")?;
            if !authorities.contains(&basis) {
                authorities.push(basis);
            }
            evaluate_claim_regions(claim)?
                .ok_or("observation: payout program is not piecewise-constant over fixing")?
        }
    };
    Ok(Pricing {
        fixing,
        regions,
        authorities,
    })
}

fn declared(award: &MeasuredAward) -> Result<ClaimRegions, Refusal> {
    let has_slope = award
        .legs()
        .any(|leg| !leg.left_slope.is_zero() || !leg.piece.slope.is_zero());
    // The kernel has already converted the strike and all three awards to contract units.
    // An alternative payment basis only forces mass when it gives the same award.
    let cell = |normal: &Q| {
        let mut values = vec![Some(Resolution::Determined(normal.clone()))];
        if let Some((_, delayed)) = &award.delayed {
            values.push(Some(Resolution::Determined(delayed.clone())));
        }
        if let Some((lo, hi)) = &award.determination {
            if lo == hi {
                values.push(Some(Resolution::Determined(lo.clone())));
            } else {
                values.push(None);
            }
        }
        values
    };
    let mut knots: Vec<Q> = award
        .legs()
        .map(|leg| leg.piece.start_knot.clone())
        .collect();
    if has_slope && matches!(award.domain, UnderlyingDomain::NonNegative) {
        knots.push(Q::zero());
    }
    knots.sort_by(|a, b| match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    });
    knots.dedup();

    let linear = LinearPayoff {
        upper: award.upper.clone(),
        domain: award.domain,
        legs: award.legs().cloned().collect(),
        delayed: award.delayed.as_ref().map(|(_, q)| q.clone()),
        determination: award.determination.clone(),
        rounding: None,
    };

    if !has_slope {
        let mut cells = Vec::with_capacity(2 * knots.len() + 1);
        let left_val = match knots.first() {
            Some(first) => linear.eval_left_limit(first),
            None => Q::zero(),
        };
        cells.push(cell(&left_val));
        for k in &knots {
            cells.push(cell(&linear.eval_point(k)));
            cells.push(cell(&linear.eval_right_limit(k)));
        }
        return Ok(ClaimRegions {
            knots,
            cells,
            linear: None,
        });
    }

    // Retain exact flat-wing extreme outcomes (`0` and `upper`) in `cells` for flat-wing joint
    // coupling and `regions::compile` guards, leaving interior/sloped cells open (`None`) while
    // `linear` supplies exact adaptive quadrature and multi-milestone Local-Jensen credal laws.
    let is_extreme = |val: &Q| val.is_zero() || award.upper.as_ref() == Some(val);
    let mut cells = Vec::with_capacity(2 * knots.len() + 1);
    let left_ray_slope = linear.slope_on_interval(None);
    if left_ray_slope.is_zero() {
        let v = match knots.first() {
            Some(first) => linear.eval_left_limit(first),
            None => Q::zero(),
        };
        if is_extreme(&v) {
            cells.push(cell(&v));
        } else {
            cells.push(vec![None]);
        }
    } else {
        cells.push(vec![None]);
    }
    for k in &knots {
        let at_v = linear.eval_point(k);
        if is_extreme(&at_v) {
            cells.push(cell(&at_v));
        } else {
            cells.push(vec![None]);
        }
        let interval_slope = linear.slope_on_interval(Some(k));
        if interval_slope.is_zero() {
            let v = linear.eval_right_limit(k);
            if is_extreme(&v) {
                cells.push(cell(&v));
            } else {
                cells.push(vec![None]);
            }
        } else {
            cells.push(vec![None]);
        }
    }

    Ok(ClaimRegions {
        knots,
        cells,
        linear: Some(linear),
    })
}
