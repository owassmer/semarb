//! The growth comparison may put the two portfolios in different worst worlds. A surplus
//! has to survive subtraction *in the same world*, with the same fill bit on each leg.

use super::{FactoredDomain, FactoredLeg, FactoredScope, Tier, Q};
use exact::factored::wealth_range;

/// Log is strictly increasing on solvent wealth and continuation is common. Free cash and
/// held claims cancel, leaving (chosen - held) × cash on each filled leg. Put the sign on
/// the cash so that even a cancellation has a nonnegative quantity in the exact kernel.
fn increment(domain: &FactoredDomain, chosen: &[Q], held: &[Q]) -> (FactoredDomain, Vec<Q>) {
    let delta: Vec<Q> = chosen.iter().zip(held).map(|(x, h)| x.sub(h)).collect();
    let scopes = domain
        .scopes
        .iter()
        .map(|scope| FactoredScope {
            worlds: scope.worlds,
            base: vec![Q::zero(); scope.worlds],
            continuation: vec![Q::zero(); scope.worlds],
            legs: scope
                .legs
                .iter()
                .filter(|leg| !delta[leg.column].is_zero())
                .map(|leg| FactoredLeg {
                    column: leg.column,
                    cash: if delta[leg.column].is_negative() {
                        leg.cash.iter().map(Q::neg).collect()
                    } else {
                        leg.cash.clone()
                    },
                })
                .collect(),
            terms: Vec::new(),
        })
        .collect();
    let change = FactoredDomain {
        free_wealth: Q::zero(),
        scopes,
        bounds: Vec::new(),
        columns: domain.columns,
    };
    (change, delta.iter().map(Q::abs).collect())
}

fn classify(change: &FactoredDomain, quantities: &[Q]) -> Tier {
    if wealth_range(change, quantities).0.is_positive() {
        Tier::CertifiedSurplus
    } else {
        Tier::CredalGrowth
    }
}

/// Only called after the growth test succeeds. With exclusively optional fills the no-fill
/// realization ties holding, even when every law in K gives that realization zero mass.
pub(super) fn tier(domain: &FactoredDomain, chosen: &[Q], held: &[Q]) -> Tier {
    let (change, quantities) = increment(domain, chosen, held);
    classify(&change, &quantities)
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use super::{classify, increment};
    use exact::factored::{point_value, wealth_range, FactoredPoint};

    // One bankroll unit is $10.
    fn cents(n: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(1000).unwrap())
    }

    // A working 40¢ bid on a $1 binary and a held claim paying 10¢ if the binary loses.
    fn working_bid() -> Joint {
        Joint {
            problem: FactoredProblem {
                domain: FactoredDomain {
                    free_wealth: Q::one(),
                    scopes: vec![FactoredScope {
                        worlds: 2,
                        base: vec![cents(10), Q::zero()],
                        continuation: vec![Q::zero(); 2],
                        legs: vec![FactoredLeg {
                            column: 0,
                            cash: vec![cents(40).neg(), cents(60)],
                        }],
                        terms: Vec::new(),
                    }],
                    bounds: Vec::new(),
                    columns: 1,
                },
                portfolio_a: SparseMatrix {
                    rows: 1,
                    columns: 2,
                    coefficients: (0..2)
                        .map(|column| SparseCoefficient {
                            row: 0,
                            column,
                            value: Q::one(),
                        })
                        .collect(),
                },
                portfolio_b: vec![Q::one()],
            },
            columns: vec![Column {
                source: Source::Working { scope: 0, order: 0 },
                kind: ActKind::CancelOrder,
                unit: Vec::new(),
                units: Q::one(),
                hold: Q::one(),
            }],
            hold: vec![Q::one()],
            bankroll: PosQ::whole(PosMag::from_u64(10).unwrap()),
            precision: cents(1),
            refusals: BTreeMap::new(),
            pool_rows: Vec::new(),
            reserved: vec![Vec::new()],
            release: vec![None],
        }
    }

    #[test]
    fn cancelling_improves_the_worst_case_but_forfeits_a_winning_fill() {
        let joint = working_bid();
        let domain = &joint.problem.domain;
        let decision = decide(&joint).unwrap();
        assert!(decision.units == [Q::zero()]);
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        // Holding's minimum is the filled loser. After cancelling, the winner is poorest.
        assert!(wealth_range(domain, &joint.hold).0 == cents(970));
        assert!(wealth_range(domain, &decision.units).0 == cents(1000));
        let (change, quantities) = increment(domain, &decision.units, &joint.hold);
        assert!(wealth_range(&change, &quantities) == (cents(60).neg(), cents(40)));

        // Enumerate every joint realization independently on the original portfolios.
        for world in 0..2 {
            for filled in [false, true] {
                let point = FactoredPoint {
                    worlds: vec![world],
                    fills: vec![vec![filled]],
                };
                let wealth = |units: &[Q]| match point_value(domain, units, &point) {
                    Opt::Some { value } => value.0,
                    Opt::None => panic!("missing binary realization"),
                };
                let expected = match (filled, world) {
                    (false, _) => Q::zero(),
                    (true, 0) => cents(40),
                    (true, _) => cents(60).neg(),
                };
                assert!(wealth(&decision.units).sub(&wealth(&joint.hold)) == expected);
            }
        }
    }

    #[test]
    fn surplus_requires_a_strictly_positive_minimum_after_costs() {
        let joint = working_bid();
        let (mut change, quantities) = increment(&joint.problem.domain, &[Q::zero()], &joint.hold);
        // A separate unconditional 70¢ receipt covers even the 60¢ foregone winner.
        // This is a control on the certificate. The optional bid alone pays no such receipt.
        change.free_wealth = cents(70);
        assert!(wealth_range(&change, &quantities).0 == cents(10));
        assert_eq!(classify(&change, &quantities), Tier::CertifiedSurplus);
        change.free_wealth = cents(60);
        assert_eq!(classify(&change, &quantities), Tier::CredalGrowth);
    }

    #[test]
    fn a_fill_certain_under_the_law_leaves_the_no_fill_world_in_gamma() {
        let mut joint = working_bid();
        joint.columns[0].source = Source::Menu {
            scope: 0,
            alternative: 0,
        };
        joint.columns[0].kind = ActKind::Take;
        joint.columns[0].hold = Q::zero();
        joint.hold[0] = Q::zero();
        // A new order earns 40¢ in either world if filled. Without evidence it can tie.
        joint.problem.domain.scopes[0].legs[0].cash = vec![cents(40); 2];
        assert_eq!(decide(&joint).unwrap().tier, None);

        // A lower bound of one on total fill probability changes the growth decision.
        let domain = &mut joint.problem.domain;
        for world in 0..2 {
            domain.scopes[0].terms.push(FactoredTerm {
                row: 0,
                world,
                legs: vec![0],
                coefficient: Q::one(),
            });
        }
        domain.bounds.push(Q::one());
        let decision = decide(&joint).unwrap();
        assert!(decision.units == [Q::one()]);
        assert_eq!(decision.tier, Some(Tier::CredalGrowth));
        let (change, quantities) = increment(&joint.problem.domain, &decision.units, &joint.hold);
        assert!(wealth_range(&change, &quantities) == (Q::zero(), cents(40)));
    }
}
