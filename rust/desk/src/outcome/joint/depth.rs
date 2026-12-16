//! A smaller IOC still walks from the best price. A linear bound for
//! the touch relaxes that walk, but is never a certificate for it.
use crate::outcome::menu::RouteLadder;
use super::{Column, Scoped, Source};
use exact::{
    certificate::{Verdict, WitnessKind, WitnessLoc},
    liquidity::{check_shared_liquidity, RouteUse},
    num::Q,
};
use proposer::qmath::{q_div, verdict_to_result, ProposerError};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::liquidity::PortfolioInventory;

struct Walk {
    column: usize,
    per_unit: Q,
    routes: RouteLadder,
    touch: RouteUse,
}

#[derive(Default)]
pub(super) struct Depth {
    inventory: Arc<PortfolioInventory>,
    reserved: Arc<Vec<RouteUse>>,
    ladder: Vec<Walk>,
    // A segment is immutable. One representative proves identity for
    // every level and mirrored route validated in that same segment.
    representatives: Box<[u64]>,
}

impl super::Joint {
    /// Include the entire selected portfolio and all prior reservations
    /// when asking whether a reverse walk is executable on this cut.
    pub(in crate::outcome) fn covers_reverse(
        &self, decision: &super::Decision, inventory: &PortfolioInventory, reverse: &[RouteUse],
    ) -> Result<bool, String> {
        let units = decision.changed.iter().map(|&i| (i, decision.units[i].clone())).collect();
        let armed = self.depth.with_armed(&units)?;
        let (resources, routes) = capacities(inventory, &armed, reverse).map_err(|e| e.to_string())?;
        Ok(matches!(
            check_shared_liquidity(&resources, &routes, &armed, reverse),
            Verdict::Established { .. }
        ))
    }
}

fn invalid(reason: &str) -> ProposerError {
    ProposerError::InvalidInput(reason.to_owned())
}

pub(super) fn capacities(
    inventory: &PortfolioInventory, reserved: &[RouteUse], proposed: &[RouteUse],
) -> Result<(Vec<exact::liquidity::ResourceCapacity>, Vec<exact::liquidity::RouteCapacity>), ProposerError> {
    // Segment IDs are local to the history of the depth index. Use
    // first economic occurrence for a reproducible conflict witness.
    let mut ids = BTreeSet::new();
    let mut shared = BTreeSet::new();
    let mut routes = Vec::new();
    let mut resources = Vec::new();
    for usage in proposed.iter().chain(reserved) {
        if !ids.insert(usage.route_id) {
            continue;
        }
        let route = inventory.route_capacity(usage.route_id)
            .ok_or_else(|| invalid("missing execution route"))?;
        if shared.insert(route.resource_id) {
            resources.push(inventory.resource_capacity(route.resource_id)
                .ok_or_else(|| invalid("missing depth resource"))?);
        }
        routes.push(route);
    }
    Ok((resources, routes))
}

impl Depth {
    pub(super) fn bind_until(
        scoped: &Scoped,
        columns: &[Column],
        budget: &super::Budget<'_>,
    ) -> Result<Self, super::BuildError> {
        let Some(menu) = scoped.menus.first() else {
            return Ok(Self::default());
        };
        let mut representatives = BTreeMap::new();
        let mut register = |id| -> Result<(), super::BuildError> {
            budget.check()?;
            let segment = menu.inventory.route_segment(id).ok_or("unbound depth route")?;
            representatives.entry(segment).or_insert(id);
            Ok(())
        };
        for usage in menu.reserved_uses.iter() {
            register(usage.route_id)?;
        }
        let mut checked = BTreeSet::new();
        let mut ladder = Vec::new();
        for (c, col) in columns.iter().enumerate() {
            budget.check()?;
            let Source::Menu { scope, alternative } = col.source else {
                continue;
            };
            let alt = &scoped.menus[scope].alternatives[alternative];
            if alt.route_uses.is_empty() {
                continue;
            }
            let mut routes = alt.route_uses.iter();
            for leg in col.unit.iter().filter(|l| l.mode.immediate()) {
                let total = leg.quantity.mul(&col.units);
                let path = routes.next().ok_or("IOC lacks its native ladder")?;
                let (_, touch) = path.prefix(&total).next().ok_or("empty IOC prefix")?;
                if checked.insert(path.0.as_ptr()) {
                    for &(id, _) in path.0.iter() {
                        register(id)?;
                    }
                }
                ladder.push(Walk {
                    column: c,
                    per_unit: leg.quantity.clone(),
                    routes: path.clone(),
                    touch,
                });
            }
            if routes.next().is_some() {
                return Err("extra depth after the last leg".into());
            }
        }
        Ok(Self {
            inventory: menu.inventory.clone(),
            reserved: menu.reserved_uses.clone(),
            ladder,
            representatives: representatives.into_values().collect(),
        })
    }

    /// Every native prefix and each outstanding reservation must still
    /// belong to the identical immutable route and resource segment.
    pub(super) fn current(&self, scoped: &Scoped) -> bool {
        let Some(menu) = scoped.menus.first() else {
            return self.ladder.is_empty() && self.reserved.is_empty();
        };
        if self.reserved != menu.reserved_uses {
            return false;
        }
        if Arc::ptr_eq(&self.inventory, &menu.inventory) {
            return true;
        }
        self.representatives.iter().all(|&id| self.inventory.shares_route(&menu.inventory, id))
    }

    /// Compare the nonlinear executable-depth constraints after native
    /// rebinding. Equal touch rows alone say nothing about deeper levels.
    /// Segment identity covers every capacity and shared resource on it.
    pub(super) fn same_constraints(&self, other: &Self) -> bool {
        self.reserved == other.reserved
            && self.ladder.len() == other.ladder.len()
            && self.ladder.iter().zip(&other.ladder).all(|(a, b)| {
                a.column == b.column && a.per_unit == b.per_unit
                    && (Arc::ptr_eq(&a.routes.0, &b.routes.0) || a.routes.0 == b.routes.0)
            })
            && (Arc::ptr_eq(&self.inventory, &other.inventory)
                || self.representatives.iter().all(|&id| self.inventory.shares_route(&other.inventory, id)))
    }

    /// min(per_unit*x, touch) is concave. Its endpoint chord is a
    /// necessary condition on a feasible order. Deeper slices start at
    /// zero and must not charge a partial ticket before the touch is gone.
    pub(super) fn touches(&self) -> impl Iterator<Item = (usize, &RouteUse)> {
        self.ladder
            .iter()
            .map(|s| (s.column, &s.touch))
    }

    /// Previously granted takes consume actual native prefixes, including
    /// levels below the touch. They cannot participate in a residual split.
    pub(super) fn with_armed(&self, units: &BTreeMap<usize, Q>) -> Result<Vec<RouteUse>, String> {
        let mut reserved = self.reserved.as_ref().clone();
        self.extend_prefixes(units, &mut reserved)?;
        Ok(reserved)
    }

    fn extend_prefixes(&self, units: &BTreeMap<usize, Q>, reserved: &mut Vec<RouteUse>) -> Result<(), String> {
        for (walk, amount) in self.selected_walks(units) {
            let quantity = walk.per_unit.mul(amount);
            let mut covered = Q::zero();
            for (before, usage) in walk.routes.prefix(&quantity) {
                covered = before.add(&usage.quantity);
                reserved.push(usage);
            }
            if covered != quantity {
                return Err("armed quantity exceeds native ladder".into());
            }
        }
        Ok(())
    }

    /// An IOC prefix depends only on its own size. Charge both the native
    /// route and its underlying resource, including mirrored routes.
    pub(super) fn charges(
        &self,
        units: &BTreeMap<usize, Q>,
        include_standing: bool,
        mut charge: impl FnMut(super::exposure::Limit, &Q, &Q),
    ) -> Result<(), String> {
        use super::exposure::Limit;
        let mut uses = Vec::new();
        self.extend_prefixes(units, &mut uses)?;
        let standing = if include_standing { self.reserved.as_slice() } else { &[] };
        for usage in uses.iter().chain(standing) {
            let route = self.inventory.route_capacity(usage.route_id)
                .ok_or("missing armed route")?;
            let resource = self.inventory.resource_capacity(route.resource_id)
                .ok_or("missing armed resource")?;
            let amount = exact::liquidity::resource_quantity(
                std::slice::from_ref(&route), &[], std::slice::from_ref(usage), resource.id,
            );
            charge(Limit::Route(route.id), &route.capacity, &usage.quantity);
            charge(Limit::Resource(resource.id), &resource.capacity, &amount);
        }
        Ok(())
    }

    pub(super) fn conflict(&self, x: &[Q]) -> Result<BTreeMap<usize, Q>, ProposerError> {
        self.conflict_against(x, &self.reserved)
    }

    /// An exact refutation gives an excess e in native route or resource
    /// units. For m positive contributions at least one must decrease by
    /// e/m. Invert those staircase segments to cover every feasible child.
    pub(super) fn conflict_against(&self, x: &[Q], reserved: &[RouteUse]) -> Result<BTreeMap<usize, Q>, ProposerError> {
        self.check_walks(self.ladder.iter().map(|walk| (walk, &x[walk.column])), reserved)
    }

    pub(super) fn conflict_sparse(&self, selected: &BTreeMap<usize, Q>) -> Result<bool, ProposerError> {
        self.check_walks(self.selected_walks(selected), &self.reserved)
            .map(|splits| !splits.is_empty())
    }

    fn selected_walks<'a>(
        &'a self,
        selected: &'a BTreeMap<usize, Q>,
    ) -> impl Iterator<Item = (&'a Walk, &'a Q)> {
        // bind_until appends every leg of a column contiguously, in column order.
        selected.iter().flat_map(move |(&column, units)| {
            let start = self.ladder.partition_point(|walk| walk.column < column);
            self.ladder[start..].iter().take_while(move |walk| walk.column == column)
                .map(move |walk| (walk, units))
        })
    }

    fn check_walks<'a>(
        &self,
        walks: impl Iterator<Item = (&'a Walk, &'a Q)>,
        reserved: &[RouteUse],
    ) -> Result<BTreeMap<usize, Q>, ProposerError> {
        let mut proposed = Vec::new();
        let mut selected = Vec::new();
        for (walk, units) in walks {
            if !units.is_positive() {
                continue;
            }
            let total = units.mul(&walk.per_unit);
            let mut covered = Q::zero();
            for (before, usage) in walk.routes.prefix(&total) {
                covered = before.add(&usage.quantity);
                proposed.push(usage);
                selected.push((walk, before));
            }
            if covered != total {
                return Err(invalid("selected quantity exceeds native ladder"));
            }
        }
        if proposed.is_empty() {
            return Ok(BTreeMap::new());
        }
        let (resources, routes) = capacities(&self.inventory, reserved, &proposed)?;
        let (kind, index, excess) =
            match check_shared_liquidity(&resources, &routes, reserved, &proposed) {
                Verdict::Established { .. } => return Ok(BTreeMap::new()),
                Verdict::Refuted {
                    kind,
                    loc: WitnessLoc::Index { index },
                    violation,
                } => (kind, index, violation),
                verdict @ (Verdict::Refuted { .. } | Verdict::Rejected { .. }) => {
                    verdict_to_result(verdict)?;
                    return Err(invalid("depth refutation has no resource index"));
                }
            };
        let mut participants = Vec::new();
        for (slice, usage) in selected.iter().zip(&proposed) {
            let route = self
                .inventory
                .route_capacity(usage.route_id)
                .ok_or_else(|| invalid("missing charged route"))?;
            let scale = if kind == WitnessKind::LiquidityRouteCapacity {
                if routes[index].id != route.id {
                    continue;
                }
                Q::one()
            } else if kind == WitnessKind::LiquidityResourceCapacity {
                if resources[index].id != route.resource_id {
                    continue;
                }
                route.units.clone()
            } else {
                return Err(invalid("unexpected liquidity witness"));
            };
            participants.push((slice, &usage.quantity, scale));
        }
        let count =
            u64::try_from(participants.len()).map_err(|_| invalid("depth participant count"))?;
        let share = q_div(&excess, &Q::from_u64(count))?;
        let mut splits = BTreeMap::<usize, Q>::new();
        for ((walk, before), used, scale) in participants {
            let reduced = used.sub(&q_div(&share, &scale)?);
            if reduced.is_negative() {
                continue;
            }
            let limit = q_div(&before.add(&reduced), &walk.per_unit)?
                .floored()
                .floor
                .to_q();
            let cap = splits.entry(walk.column).or_insert_with(|| limit.clone());
            *cap = (*cap).max(&limit);
        }
        if splits.is_empty() {
            return Err(invalid("reserved depth alone exceeds inventory"));
        }
        Ok(splits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::markout::tests::coinbase_book;
    use exact::schema::Side;
    use view::liquidity::NativeRouteKey;

    #[test]
    fn a_shorter_take_restarts_at_the_touch_and_cannot_reuse_it() {
        let (fold, _) = coinbase_book();
        let listing = fold
            .view()
            .resolved_listing_by_code("coinbase", "BTC-USD")
            .unwrap()
            .agreement;
        let book = fold.folded().market.book("coinbase", &listing).unwrap();
        let first = book.asks.first().unwrap();
        let inventory = view::liquidity::LiquidityInventory::at(fold.folded(), &fold.view().current_utc().unwrap());
        let key = NativeRouteKey {
            origin: "coinbase".into(),
            listing,
            side: Side::Buy,
            price: first.price.clone(),
        };
        let route_id = inventory.route(&key).unwrap().id;
        let half = q_div(&first.qty, &Q::from_u64(2)).unwrap();
        let at_touch = |column| Walk {
            column,
            per_unit: half.clone(),
            routes: RouteLadder::single(route_id, first.qty.clone()),
            touch: RouteUse {
                route_id,
                quantity: first.qty.clone(),
            },
        };
        let mut depth = Depth {
            inventory: Arc::new(inventory.into()),
            reserved: Arc::new(Vec::new()),
            ladder: vec![at_touch(0), at_touch(1)],
            representatives: Box::new([route_id]),
        };
        let mut rebound = Depth {
            inventory: depth.inventory.clone(),
            reserved: depth.reserved.clone(),
            ladder: vec![at_touch(0), at_touch(1)],
            representatives: depth.representatives.clone(),
        };
        assert!(depth.same_constraints(&rebound));
        rebound.ladder[1].routes = RouteLadder::single(route_id, half.clone());
        assert!(!depth.same_constraints(&rebound));
        rebound.ladder[1] = at_touch(1);
        assert!(depth.conflict(&[Q::one(), Q::one()]).unwrap().is_empty());
        let split = depth.conflict(&[Q::one(), Q::from_u64(2)]).unwrap();
        assert!(split[&0] == Q::zero() && split[&1] == Q::one());
        let both = BTreeMap::from([(0, Q::one()), (1, Q::one())]);
        let conflicts = |depth: &Depth, entries: &BTreeMap<usize, Q>| {
            let mut slack = BTreeMap::new();
            depth.charges(entries, true, |key, bound, amount| {
                let remaining = slack.entry(key).or_insert_with(|| bound.clone());
                *remaining = remaining.sub(amount);
            }).unwrap();
            let conflict = slack.values().any(Q::is_negative);
            assert_eq!(conflict, depth.conflict_sparse(entries).unwrap());
            conflict
        };
        assert!(!conflicts(&depth, &both));
        let excess = BTreeMap::from([(0, Q::one()), (1, Q::from_u64(2))]);
        assert!(conflicts(&depth, &excess));
        let armed = depth.with_armed(&BTreeMap::from([(0, Q::one())])).unwrap();
        let residual = depth.conflict_against(&[Q::zero(), Q::from_u64(2)], &armed).unwrap();
        assert!(residual.len() == 1 && residual[&1] == Q::one());
        assert!(depth.conflict_against(&[Q::zero(), Q::one()], &armed).unwrap().is_empty());
        depth.reserved = Arc::new(vec![RouteUse {
            route_id,
            quantity: half,
        }]);
        assert!(!depth.same_constraints(&rebound));
        // A reservation elsewhere in the portfolio must not disable
        // screening or disappear when the final candidate is projected.
        use crate::outcome::{joint::{LawBook, PricingCut}, tests::decision::one_take};
        let (mut scoped, funds, _) = one_take(10);
        scoped.menus[0].inventory = depth.inventory.clone();
        scoped.menus[0].reserved_uses = depth.reserved.clone();
        let laws = LawBook::new(&[], &[]);
        let cut = PricingCut::for_family(&scoped, &funds, &laws, &[]);
        let joint = cut.assemble_bounded(&laws, &BTreeMap::new(), None).unwrap().unwrap();
        assert_eq!(joint.projected_columns(), 1);
        assert!(Arc::ptr_eq(&joint.depth.reserved, &depth.reserved));
        assert_eq!(joint.depth.representatives.as_ref(), &[route_id]);
        assert!(conflicts(&depth, &both));
        assert!(!conflicts(&depth, &BTreeMap::from([(0, Q::one())])));
        assert!(!depth.conflict(&[Q::one(), Q::one()]).unwrap().is_empty());
        assert!(depth.conflict(&[Q::one(), Q::zero()]).unwrap().is_empty());
    }
}
