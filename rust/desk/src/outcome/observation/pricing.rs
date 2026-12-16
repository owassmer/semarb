//! Bind the published statistic separately from the contractual payout. A declared strike
//! supplies the payout even when the reader learned only what quantity the issuer reports.
use super::{
    evaluate_claim_regions, ClaimRegions, LoweredClaim, Refusal, Resolution, WallAuthority,
};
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
    if award.legs().any(|leg| !leg.left_slope.is_zero() || !leg.piece.slope.is_zero()) {
        return Err("observation: measured award varies inside an open interval");
    }
    // The kernel has already converted the strike and all three awards to contract units.
    // An alternative payment basis only forces mass when it gives the same award.
    let cell = |normal: &exact::num::Q| {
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
    // Every leg's knot cuts the line; each cell pays the sum of the legs there: below the first
    // knot, at each knot, and on each open interval after it.
    let mut knots: Vec<exact::num::Q> = award.legs().map(|leg| leg.piece.start_knot.clone()).collect();
    knots.sort_by(|a, b| match a.compare(b) {
        exact::num::Cmp::Less => std::cmp::Ordering::Less,
        exact::num::Cmp::Equal => std::cmp::Ordering::Equal,
        exact::num::Cmp::Greater => std::cmp::Ordering::Greater,
    });
    knots.dedup();
    let paid = |at: &dyn Fn(&exact::payout::measured::Measured) -> exact::num::Q| {
        award.legs().fold(exact::num::Q::zero(), |sum, leg| sum.add(&at(leg)))
    };
    let side = |leg: &exact::payout::measured::Measured, x: &exact::num::Q| match x.compare(&leg.piece.start_knot) {
        exact::num::Cmp::Less => leg.left_limit.clone(),
        exact::num::Cmp::Equal => leg.piece.at_knot.clone(),
        exact::num::Cmp::Greater => leg.piece.right_limit.clone(),
    };
    let mut cells = Vec::with_capacity(2 * knots.len() + 1);
    // Below the first knot every leg pays its left limit.
    cells.push(cell(&paid(&|leg| leg.left_limit.clone())));
    for k in &knots {
        cells.push(cell(&paid(&|leg| side(leg, k))));
        // Just past k: a leg whose knot is k or below pays its right limit, one above, its left.
        cells.push(cell(&paid(&|leg| match leg.piece.start_knot.compare(k) {
            exact::num::Cmp::Less | exact::num::Cmp::Equal => leg.piece.right_limit.clone(),
            exact::num::Cmp::Greater => leg.left_limit.clone(),
        })));
    }
    Ok(ClaimRegions { knots, cells })
}
