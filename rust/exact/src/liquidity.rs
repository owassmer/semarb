//! Source-bound shared execution capacity, retaining every native execution route.
//!
//! An inventory contains one capacity for each underlying resource, from one authoritative
//! source observation. A route identifies that same observation and a strictly positive change
//! of quantity units. Its own displayed depth is an additional constraint, not another copy of
//! the underlying capacity. Uses from every selected scope and every outstanding reservation are
//! added before either constraint is checked. Route fees, permissions and cash paths remain the
//! caller's native route coordinates; this verifier never replaces one route with another.
//!
//! Source identities are interned by the evidence compiler. The compiler must bind an observation
//! to its source, stream, epoch and revision and establish that it remains usable at the decision
//! cut. Merely equal timestamps, complementary payouts or equal numeric sequence counters do not
//! establish that premise. Independent resources need not have simultaneous observations. Aliases
//! of one resource must reference its one selected authoritative observation; asynchronous alias
//! quantities are never summed, maximized or silently treated as a coherent snapshot here.

use alloc::vec::Vec;

use crate::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use crate::num::{Cmp, Q};

/// One underlying resource in its native capacity unit. Zero identities mean missing evidence.
#[derive(Clone, PartialEq, Eq)]
pub struct ResourceCapacity {
    pub id: u64,
    pub source: u64,
    pub observation: u64,
    pub capacity: Q,
}

/// One executable native route, in its own quantity unit. `units` is resource units per route
/// unit. `source` and `observation` reference the authoritative resource observation, not a claim
/// that this route's native book arrived at the same time as every other route's book.
#[derive(Clone, PartialEq, Eq)]
pub struct RouteCapacity {
    pub id: u64,
    pub resource_id: u64,
    pub source: u64,
    pub observation: u64,
    pub units: Q,
    pub capacity: Q,
}

/// One native route use. Repeated route IDs are intentional: separate scopes or reservations
/// consume cumulatively. The inventory, in contrast, may not repeat a resource or route ID.
#[derive(Clone, PartialEq, Eq)]
pub struct RouteUse {
    pub route_id: u64,
    pub quantity: Q,
}

/// Exact totals in inventory order, including both existing reservations and the proposed uses.
#[derive(Clone, PartialEq, Eq)]
pub struct LiquidityAdmission {
    pub resource_used: Vec<Q>,
    pub route_used: Vec<Q>,
}

fn resource_is_new(resources: &[ResourceCapacity], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if resources[i].id == resources[index].id {
            return false;
        }
        i += 1;
    }
    true
}

fn route_is_new(routes: &[RouteCapacity], index: usize) -> bool {
    let mut i = 0;
    while i < index {
        if routes[i].id == routes[index].id {
            return false;
        }
        i += 1;
    }
    true
}

/// A resource binding is explicit and exact. No observation is selected by numerical recency
/// here: incomparable publisher revisions cannot be ordered by their interned identity.
fn resource_binding(resources: &[ResourceCapacity], route: &RouteCapacity) -> bool {
    let mut i = 0;
    while i < resources.len() {
        if resources[i].id == route.resource_id {
            return resources[i].source == route.source
                && resources[i].observation == route.observation;
        }
        i += 1;
    }
    false
}

fn route_present(routes: &[RouteCapacity], route_id: u64) -> bool {
    let mut i = 0;
    while i < routes.len() {
        if routes[i].id == route_id {
            return true;
        }
        i += 1;
    }
    false
}

fn uses_resolve(routes: &[RouteCapacity], uses: &[RouteUse]) -> bool {
    let mut i = 0;
    while i < uses.len() {
        if uses[i].quantity.is_negative() || !route_present(routes, uses[i].route_id) {
            return false;
        }
        i += 1;
    }
    true
}

/// Sum every use of one native route, including repeated appearances in different scopes.
pub fn route_quantity(uses: &[RouteUse], route_id: u64) -> Q {
    let mut total = Q::zero();
    let mut i = 0;
    while i < uses.len() {
        if uses[i].route_id == route_id {
            total = total.add(&uses[i].quantity);
        }
        i += 1;
    }
    total
}

/// Conversion and aggregation over every native route representing the underlying resource.
pub fn resource_quantity(
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
    proposed: &[RouteUse],
    resource_id: u64,
) -> Q {
    let mut total = Q::zero();
    let mut i = 0;
    while i < routes.len() {
        if routes[i].resource_id == resource_id {
            let existing = route_quantity(reserved, routes[i].id);
            let additional = route_quantity(proposed, routes[i].id);
            let quantity = existing.add(&additional);
            total = total.add(&routes[i].units.mul(&quantity));
        }
        i += 1;
    }
    total
}

fn check_resource_inventory(resources: &[ResourceCapacity]) -> Verdict<()> {
    let mut i = 0;
    while i < resources.len() {
        if resources[i].id == 0 || resources[i].source == 0 || resources[i].observation == 0 {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityMissing,
            };
        }
        if !resource_is_new(resources, i) {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityConflict,
            };
        }
        if resources[i].capacity.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityCapacityNegative,
            };
        }
        i += 1;
    }
    Verdict::Established { checked: () }
}

fn check_route_inventory(resources: &[ResourceCapacity], routes: &[RouteCapacity]) -> Verdict<()> {
    let mut j = 0;
    while j < routes.len() {
        let route = &routes[j];
        if route.id == 0 || route.resource_id == 0 || route.source == 0 || route.observation == 0 {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityMissing,
            };
        }
        if !route_is_new(routes, j) {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityConflict,
            };
        }
        if !resource_binding(resources, route) {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityObservationMismatch,
            };
        }
        if !route.units.is_positive() {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityUnitNonPositive,
            };
        }
        if route.capacity.is_negative() {
            return Verdict::Rejected {
                reason: RejectReason::LiquidityCapacityNegative,
            };
        }
        j += 1;
    }
    Verdict::Established { checked: () }
}

fn check_route_capacities(
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
    proposed: &[RouteUse],
) -> Verdict<Vec<Q>> {
    let mut route_used = Vec::new();
    let mut k = 0;
    while k < routes.len() {
        let existing = route_quantity(reserved, routes[k].id);
        let additional = route_quantity(proposed, routes[k].id);
        let used = existing.add(&additional);
        if let Cmp::Greater = used.compare(&routes[k].capacity) {
            return Verdict::Refuted {
                kind: WitnessKind::LiquidityRouteCapacity,
                loc: WitnessLoc::Index { index: k },
                violation: used.sub(&routes[k].capacity),
            };
        }
        route_used.push(used);
        k += 1;
    }
    Verdict::Established {
        checked: route_used,
    }
}

fn check_resource_capacities(
    resources: &[ResourceCapacity],
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
    proposed: &[RouteUse],
) -> Verdict<Vec<Q>> {
    let mut resource_used = Vec::new();
    let mut r = 0;
    while r < resources.len() {
        let used = resource_quantity(routes, reserved, proposed, resources[r].id);
        if let Cmp::Greater = used.compare(&resources[r].capacity) {
            return Verdict::Refuted {
                kind: WitnessKind::LiquidityResourceCapacity,
                loc: WitnessLoc::Index { index: r },
                violation: used.sub(&resources[r].capacity),
            };
        }
        resource_used.push(used);
        r += 1;
    }
    Verdict::Established {
        checked: resource_used,
    }
}

/// Admit the complete proposed joint use against the authoritative inventory and outstanding
/// reservations. The shell must supply its own held reservations, not a proposer-selected subset.
/// Zero proposed quantity does not excuse a missing identity or an inconsistent inventory.
pub fn check_shared_liquidity(
    resources: &[ResourceCapacity],
    routes: &[RouteCapacity],
    reserved: &[RouteUse],
    proposed: &[RouteUse],
) -> Verdict<LiquidityAdmission> {
    match check_resource_inventory(resources) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    }
    match check_route_inventory(resources, routes) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    }
    if !uses_resolve(routes, reserved) || !uses_resolve(routes, proposed) {
        return Verdict::Rejected {
            reason: RejectReason::LiquidityUseUnresolved,
        };
    }
    let route_used = match check_route_capacities(routes, reserved, proposed) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    };
    let resource_used = match check_resource_capacities(resources, routes, reserved, proposed) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    };
    Verdict::Established {
        checked: LiquidityAdmission {
            resource_used,
            route_used,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn resource(id: u64, quantity: u64) -> ResourceCapacity {
        ResourceCapacity {
            id,
            source: 10 + id,
            observation: 100 + id,
            capacity: Q::from_u64(quantity),
        }
    }

    fn route(id: u64, resource: &ResourceCapacity, quantity: u64) -> RouteCapacity {
        RouteCapacity {
            id,
            resource_id: resource.id,
            source: resource.source,
            observation: resource.observation,
            units: Q::one(),
            capacity: Q::from_u64(quantity),
        }
    }

    fn use_route(route_id: u64, quantity: u64) -> RouteUse {
        RouteUse {
            route_id,
            quantity: Q::from_u64(quantity),
        }
    }

    fn established(verdict: Verdict<LiquidityAdmission>) -> LiquidityAdmission {
        match verdict {
            Verdict::Established { checked } => checked,
            Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                panic!("expected shared capacity admission")
            }
        }
    }

    #[test]
    fn mirror_aliases_share_one_capacity_across_scopes_and_reservations() {
        let resource = resource(1, 10);
        let routes = [route(11, &resource, 10), route(12, &resource, 10)];
        let reserved = [use_route(11, 2)];
        let selected = [use_route(11, 3), use_route(12, 5)];
        let checked = established(check_shared_liquidity(
            core::slice::from_ref(&resource),
            &routes,
            &reserved,
            &selected,
        ));
        assert!(checked.resource_used == vec![Q::from_u64(10)]);
        assert!(checked.route_used == vec![Q::from_u64(5), Q::from_u64(5)]);
        assert!(matches!(
            check_shared_liquidity(
                &[resource], &routes, &reserved, &[use_route(11, 3), use_route(12, 6)],
            ),
            Verdict::Refuted {
                kind: WitnessKind::LiquidityResourceCapacity,
                violation, ..
            } if violation == Q::one()
        ));
    }

    #[test]
    fn duplicated_inventory_never_creates_extra_depth() {
        let resource = resource(1, 10);
        let native = route(11, &resource, 10);
        assert!(matches!(
            check_shared_liquidity(
                &[resource.clone(), resource.clone()],
                core::slice::from_ref(&native),
                &[],
                &[use_route(11, 11)]
            ),
            Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityConflict
            }
        ));
        assert!(matches!(
            check_shared_liquidity(&[resource], &[native.clone(), native], &[], &[]),
            Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityConflict
            }
        ));
    }

    #[test]
    fn independent_resources_keep_independent_observation_times_and_capacities() {
        let first = resource(1, 10);
        let second = resource(2, 7);
        let routes = [route(11, &first, 10), route(12, &second, 7)];
        let checked = established(check_shared_liquidity(
            &[first, second],
            &routes,
            &[],
            &[use_route(11, 10), use_route(12, 7)],
        ));
        assert!(checked.resource_used == vec![Q::from_u64(10), Q::from_u64(7)]);
    }

    #[test]
    fn units_and_native_route_caps_are_both_enforced() {
        let resource = resource(1, 10);
        let mut doubled = route(11, &resource, 8);
        doubled.units = Q::from_u64(2);
        let small = route(12, &resource, 2);
        let routes = [doubled, small];
        let checked = established(check_shared_liquidity(
            core::slice::from_ref(&resource),
            &routes,
            &[],
            &[use_route(11, 4), use_route(12, 2)],
        ));
        assert!(checked.resource_used == vec![Q::from_u64(10)]);
        assert!(matches!(
            check_shared_liquidity(
                core::slice::from_ref(&resource),
                &routes,
                &[],
                &[use_route(11, 6)]
            ),
            Verdict::Refuted {
                kind: WitnessKind::LiquidityResourceCapacity,
                ..
            }
        ));
        assert!(matches!(
            check_shared_liquidity(&[resource], &routes, &[], &[use_route(12, 3)]),
            Verdict::Refuted {
                kind: WitnessKind::LiquidityRouteCapacity,
                ..
            }
        ));
    }

    #[test]
    fn conflicting_observations_and_missing_source_identity_are_rejected() {
        let resource = resource(1, 10);
        let mut native = route(11, &resource, 10);
        native.observation += 1;
        assert!(matches!(
            check_shared_liquidity(
                core::slice::from_ref(&resource),
                core::slice::from_ref(&native),
                &[],
                &[]
            ),
            Verdict::Rejected {
                reason: RejectReason::LiquidityObservationMismatch
            }
        ));
        native.observation = resource.observation;
        native.source = 0;
        assert!(matches!(
            check_shared_liquidity(&[resource], &[native], &[], &[]),
            Verdict::Rejected {
                reason: RejectReason::LiquidityIdentityMissing
            }
        ));
    }

    #[test]
    fn missing_routes_and_nonpositive_conversions_are_rejected() {
        let resource = resource(1, 10);
        let mut native = route(11, &resource, 10);
        assert!(matches!(
            check_shared_liquidity(
                core::slice::from_ref(&resource),
                core::slice::from_ref(&native),
                &[],
                &[use_route(12, 1)]
            ),
            Verdict::Rejected {
                reason: RejectReason::LiquidityUseUnresolved
            }
        ));
        native.units = Q::zero();
        assert!(matches!(
            check_shared_liquidity(&[resource], &[native], &[], &[]),
            Verdict::Rejected {
                reason: RejectReason::LiquidityUnitNonPositive
            }
        ));
    }

    #[test]
    fn repeated_native_uses_are_added_and_negative_uses_cannot_cancel_them() {
        let resource = resource(1, 10);
        let native = route(11, &resource, 10);
        assert!(matches!(
            check_shared_liquidity(
                core::slice::from_ref(&resource),
                core::slice::from_ref(&native),
                &[],
                &[use_route(11, 6), use_route(11, 5)],
            ),
            Verdict::Refuted {
                kind: WitnessKind::LiquidityRouteCapacity,
                ..
            }
        ));
        let negative = RouteUse {
            route_id: 11,
            quantity: Q::one().neg(),
        };
        assert!(matches!(
            check_shared_liquidity(&[resource], &[native], &[negative], &[use_route(11, 11)]),
            Verdict::Rejected {
                reason: RejectReason::LiquidityUseUnresolved
            }
        ));
    }
}
