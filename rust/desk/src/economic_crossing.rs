//! A static separation certificate, not a fill model. Look for ONE distribution
//! in the convex hull of the surviving joint laws pricing *every* observed side
//! inside the spread. From flat inventory, any fixed basket crossed at those
//! prices and held to terminal cash then has nonpositive robust expected gain
//! before fees. This does not price a maker's conditional-on-fill distribution.

use super::{public_payout, static_domain, Payments, ShadowAssessment, Survivor};
use exact::growth_certificate::{matrix_vector, probability_law, transpose_vector};
use exact::num::Q;
use exact::opt::Opt;
use intake::forecast::measured::Cash;
use proposer::qmath::q_dot;
use proposer::{solve_standard_form, verify_lp_solution, LpSolution, StandardFormLp};
use view::scoped_key;

/// In units of the full payout. A negative optimum is not an executable
/// recommendation: the LP has no depth, release, cost or solvency constraints.
pub struct Crossing {
    pub margin: Q,
    pub probabilities: Vec<Q>,
    /// Lower and upper expectations under the same common law.
    pub prices: Vec<Q>,
    pub upper_prices: Vec<Q>,
    pub sides: usize,
    pub levels: usize,
    pub lift: Vec<Q>,
    pub dual: Vec<Q>,
}

struct Claim {
    full: Q,
    bid: Option<Q>,
    ask: Option<Q>,
}

/// Eliminate dominated price rows, not claims or joint outcomes. Inspect every
/// positive-quantity level; neither queue order nor sort order is an assumption.
pub fn crossing(assessment: &ShadowAssessment) -> Result<Crossing, String> {
    let view = assessment.view();
    let domain = &assessment.issue().manifest.domain;
    let mut levels = 0;
    let mut claims = Vec::new();
    for id in domain.claims() {
        let listing = view.listing(&id).ok_or("missing native declaration")?;
        let (_, full) = public_payout(view, &listing)?;
        let mut claim = Claim {
            full,
            bid: None,
            ask: None,
        };
        let key = scoped_key(id.id());
        if view.payout_fixes().contains_key(&key) {
            return Err("claim already determined".into());
        }
        for ((origin, listing_key), book) in view.books() {
            if *listing_key != key || view.is_in_maintenance(origin) {
                continue;
            }
            for (side, buy) in [(&book.asks, true), (&book.bids, false)] {
                for row in side {
                    if !row.qty.is_positive() {
                        return Err("invalid displayed quantity".into());
                    }
                    levels += 1;
                    let price = &row.price;
                    if buy {
                        claim.ask = Some(match claim.ask {
                            None => price.clone(),
                            Some(q) => q.min(price),
                        });
                    } else {
                        claim.bid = Some(match claim.bid {
                            None => price.clone(),
                            Some(q) => q.max(price),
                        });
                    }
                }
            }
        }
        claims.push(claim);
    }
    let payments = Payments::issued(assessment)?;
    solve(&claims, &payments.rows, assessment.survivors(), levels)
}

fn solve(
    claims: &[Claim],
    payouts: &[Vec<Cash>],
    survivors: &[Survivor],
    levels: usize,
) -> Result<Crossing, String> {
    if claims.is_empty() || payouts.is_empty() || payouts.iter().any(|x| x.len() != claims.len()) {
        return Err("joint payout dimensions".into());
    }
    let law = static_domain(survivors, payouts.len())?;
    let width = law.projection[0].len();
    let mut sides = Vec::new();
    let mut values = Vec::new();
    for (j, claim) in claims.iter().enumerate() {
        if !claim.full.is_positive() {
            return Err("nonpositive payout unit".into());
        }
        // Row zero in the static lift is the independent hard-support row,
        // never a probability atom. The remaining rows follow the issue exactly.
        let project = |side| {
            let column = payouts
                .iter()
                .map(|w| w[j].adverse(side).cloned())
                .collect::<Result<Vec<_>, _>>()?;
            match transpose_vector(&law.projection[1..], &column, width) {
                Opt::Some { value } => Ok(value),
                Opt::None => Err("payout projection dimensions".to_owned()),
            }
        };
        let low = project(exact::schema::Side::Buy)?;
        let high = project(exact::schema::Side::Sell)?;
        // Even the most favorable value within the cell must fail to
        // improve a crossing, whichever side the optimizer chooses.
        if let Some(ask) = &claim.ask {
            sides.push((high.clone(), ask.clone(), claim.full.clone()));
        }
        if let Some(bid) = &claim.bid {
            sides.push((
                low.iter().map(Q::neg).collect(),
                bid.neg(),
                claim.full.clone(),
            ));
        }
        values.push((low, high));
    }
    if sides.is_empty() {
        return Err("no displayed sides at issuance".into());
    }
    // min -d; signed (projected price) + full payout * d <= signed touch.
    // d is unrestricted: split it into two nonnegative coordinates.
    let count = sides.len();
    let n = width + 2 + count;
    let mut a = law.a;
    let mut b = law.b;
    for row in &mut a {
        row.resize(n, Q::zero());
    }
    for (i, (mut row, bound, scale)) in sides.into_iter().enumerate() {
        row.resize(n, Q::zero());
        row[width + 1] = scale.neg();
        row[width] = scale;
        row[width + 2 + i] = Q::one();
        a.push(row);
        b.push(bound);
    }
    let mut cost = vec![Q::zero(); n];
    cost[width] = Q::one().neg();
    cost[width + 1] = Q::one();
    let lp = StandardFormLp::build(a, b, cost).map_err(|e| e.to_string())?;
    let sol = solve_standard_form(&lp).map_err(|e| e.to_string())?;
    verify_lp_solution(&lp, &sol).map_err(|e| e.to_string())?;
    let LpSolution::Optimal {
        mut primal,
        dual,
        objective,
        ..
    } = sol
    else {
        return Err("joint price LP has no finite optimum".into());
    };
    primal.truncate(width);
    let Opt::Some {
        value: probabilities,
    } = matrix_vector(&law.projection[1..], &primal)
    else {
        return Err("law projection dimensions".into());
    };
    if !probability_law(&probabilities) {
        return Err("projected weights are not a law".into());
    }
    let mut prices = Vec::with_capacity(values.len());
    let mut upper_prices = Vec::with_capacity(values.len());
    for (low, high) in values {
        prices.push(q_dot(&low, &primal).map_err(|e| e.to_string())?);
        upper_prices.push(q_dot(&high, &primal).map_err(|e| e.to_string())?);
    }
    Ok(Crossing {
        margin: objective.neg(),
        probabilities,
        prices,
        upper_prices,
        sides: count,
        levels,
        lift: primal,
        dual,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use exact::growth_certificate::ProjectedCredalDomain;
    use proposer::q_ratio_u64;

    fn point(id: u8, p: Vec<Q>) -> Survivor {
        Survivor {
            id: [id; 32],
            wealth: Q::one(),
            pending_stake: Q::zero(),
            settled_stakes: 1,
            domain: ProjectedCredalDomain {
                a: vec![vec![Q::one()]],
                b: vec![Q::one()],
                projection: p.into_iter().map(|q| vec![q]).collect(),
            },
        }
    }
    #[test]
    fn no_independent_choice_of_marginals_or_adverse_side() {
        let q = |n| q_ratio_u64(n, 10).unwrap();
        let claims = [
            Claim {
                full: q(10),
                bid: Some(q(1)),
                ask: Some(q(2)),
            },
            Claim {
                full: q(20),
                bid: Some(q(16)),
                ask: Some(q(18)),
            },
        ];
        let laws = [point(1, vec![q(10), q(0)]), point(2, vec![q(0), q(10)])];
        // Each marginal interval contains its own touch, but the same joint
        // distribution must price both claims. One rises exactly with the other.
        let value = |n| Cash {
            low: q(n),
            high: Some(q(n)),
        };
        let comoving = [vec![value(0), value(0)], vec![value(10), value(20)]];
        let c = solve(&claims, &comoving, &laws, 4).unwrap();
        assert!(c.margin == q(3).neg());
        // Reverse the dependence without changing the separate marginal sets.
        let mut offsets = [vec![value(0), value(20)], vec![value(10), value(0)]];
        let c = solve(&claims, &offsets, &laws, 4).unwrap();
        assert!(c.margin == q_ratio_u64(1, 20).unwrap());
        assert!(c.probabilities == [q_ratio_u64(17, 20).unwrap(), q_ratio_u64(3, 20).unwrap()]);
        assert!(solve(&claims, &offsets, &laws[..1], 4)
            .unwrap()
            .margin
            .is_negative());
        assert!(c.prices == c.upper_prices);
        offsets[0][0].high = Some(q(10));
        let uncertain = solve(&claims, &offsets, &laws, 4).unwrap();
        assert!(uncertain.margin.is_negative());
        assert!(uncertain.upper_prices[0] == q(10));
    }
}
