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
    let payout = &award.normal;
    if !payout.left_slope.is_zero() || !payout.piece.slope.is_zero() {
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
    Ok(ClaimRegions {
        knots: vec![payout.piece.start_knot.clone()],
        cells: vec![
            cell(&payout.left_limit),
            cell(&payout.piece.at_knot),
            cell(&payout.piece.right_limit),
        ],
    })
}
