//! Hypothetical selected-plan controls for the actual nested collectors. These
//! are checks of current cash and capacity, not a policy-return certificate.

use exact::certificate::{
    CertPoolBalance, CertPoolEntry, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use exact::decimal::{read, Exponents};
use exact::liquidity::{ResourceCapacity, RouteCapacity, RouteUse};
use exact::num::Q;
use exact::policy_binding::{
    check_policy_plan_funding, check_policy_plan_liquidity, PolicyPlanBinding, PolicyPlanLeg,
};

fn q(value: &str) -> Q {
    read(value.as_bytes(), Exponents::None).expect("exact scenario decimal")
}

fn leg(id: u64, debits: &[&str], uses: &[&str]) -> PolicyPlanLeg {
    PolicyPlanLeg {
        act_id: id,
        pool_debits: debits
            .iter()
            .map(|amount| CertPoolEntry {
                pool_id: 1,
                amount: q(amount),
            })
            .collect(),
        route_uses: uses
            .iter()
            .map(|quantity| RouteUse {
                route_id: 1,
                quantity: q(quantity),
            })
            .collect(),
        outcome_postings: Vec::new(),
    }
}

fn pool() -> CertPoolBalance {
    CertPoolBalance {
        pool_id: 1,
        cash: q("151.2345"),
        existing_encumbrance: Q::zero(),
    }
}

fn inventory() -> (Vec<ResourceCapacity>, Vec<RouteCapacity>) {
    (
        vec![ResourceCapacity {
            id: 1,
            source: 2,
            observation: 3,
            capacity: q("10"),
        }],
        vec![RouteCapacity {
            id: 1,
            resource_id: 1,
            source: 2,
            observation: 3,
            units: Q::one(),
            capacity: q("10"),
        }],
    )
}

#[test]
fn selected_plan_combines_every_leg_debit_in_one_pool() {
    let mut plan = PolicyPlanBinding {
        action: 7,
        legs: vec![
            leg(1, &["30", "40"], &[]),
            leg(2, &[], &[]),
            leg(3, &["80"], &[]),
        ],
    };
    assert!(matches!(
        check_policy_plan_funding(&plan, &[pool()]),
        Verdict::Established { checked } if checked == q("1.2345")
    ));
    plan.legs[0].pool_debits[1].amount = q("50");
    assert!(matches!(
        check_policy_plan_funding(&plan, &[pool()]),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::Pool { pool_id: 1 },
            violation,
        } if violation == q("8.7655")
    ));
}

#[test]
fn selected_plan_combines_every_route_use_with_existing_reservations() {
    let (resources, routes) = inventory();
    let reserved = vec![RouteUse {
        route_id: 1,
        quantity: q("2"),
    }];
    let mut plan = PolicyPlanBinding {
        action: 7,
        legs: vec![
            leg(1, &[], &["1", "2"]),
            leg(2, &[], &[]),
            leg(3, &[], &["5"]),
        ],
    };
    assert!(matches!(
        check_policy_plan_liquidity(&plan, &resources, &routes, &reserved),
        Verdict::Established { checked }
            if checked.route_used == vec![q("10")] && checked.resource_used == vec![q("10")]
    ));
    plan.legs[2].route_uses[0].quantity = q("6");
    assert!(matches!(
        check_policy_plan_liquidity(&plan, &resources, &routes, &reserved),
        Verdict::Refuted {
            kind: WitnessKind::LiquidityRouteCapacity,
            loc: WitnessLoc::Index { index: 0 },
            violation,
        } if violation == Q::one()
    ));
}

#[test]
fn late_unresolved_leg_is_not_omitted() {
    let (resources, routes) = inventory();
    let mut plan = PolicyPlanBinding {
        action: 7,
        legs: vec![
            leg(1, &["1"], &["1"]),
            leg(2, &[], &[]),
            leg(3, &["1"], &["1"]),
        ],
    };
    plan.legs[2].pool_debits[0].pool_id = 99;
    assert!(matches!(
        check_policy_plan_funding(&plan, &[pool()]),
        Verdict::Rejected {
            reason: RejectReason::PoolMissing
        }
    ));
    plan.legs[2].route_uses[0].route_id = 99;
    assert!(matches!(
        check_policy_plan_liquidity(&plan, &resources, &routes, &[]),
        Verdict::Rejected {
            reason: RejectReason::LiquidityUseUnresolved
        }
    ));
}
