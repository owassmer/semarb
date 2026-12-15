//! A smaller IOC still walks from the best price. A linear bound for
//! the touch relaxes that walk, but is never a certificate for it.
use super::{Column, Scoped, Source};
use exact::{
    certificate::{Verdict, WitnessKind, WitnessLoc},
    liquidity::{check_shared_liquidity, RouteUse},
    num::Q,
};
use proposer::qmath::{q_div, verdict_to_result, ProposerError};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use view::liquidity::LiquidityInventory;

struct Slice {
    column: usize,
    per_unit: Q,
    before: Q,
    route: RouteUse,
}

#[derive(Default)]
pub(super) struct Depth {
    inventory: Arc<LiquidityInventory>,
    reserved: Arc<Vec<RouteUse>>,
    ladder: Vec<Slice>,
}

fn invalid(reason: &str) -> ProposerError {
    ProposerError::InvalidInput(reason.to_owned())
}

impl Depth {
    pub(super) fn bind(scoped: &Scoped, columns: &[Column]) -> Result<Self, String> {
        let Some(menu) = scoped.menus.first() else {
            return Ok(Self::default());
        };
        let mut ladder = Vec::new();
        for (c, col) in columns.iter().enumerate() {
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
                let mut before = Q::zero();
                while before != total {
                    let route = routes.next().ok_or("IOC slices end inside a leg")?;
                    let next = before.add(&route.quantity);
                    if !route.quantity.is_positive() || total.sub(&next).is_negative() {
                        return Err("native slice crosses an order boundary".into());
                    }
                    ladder.push(Slice {
                        column: c,
                        per_unit: leg.quantity.clone(),
                        before,
                        route: route.clone(),
                    });
                    before = next;
                }
            }
            if routes.next().is_some() {
                return Err("extra depth after the last leg".into());
            }
        }
        Ok(Self {
            inventory: menu.inventory.clone(),
            reserved: menu.reserved_uses.clone(),
            ladder,
        })
    }

    /// min(per_unit*x, touch) is concave. Its endpoint chord is a
    /// necessary condition on a feasible order. Deeper slices start at
    /// zero and must not charge a partial ticket before the touch is gone.
    pub(super) fn touches(&self) -> impl Iterator<Item = (usize, &RouteUse)> {
        self.ladder
            .iter()
            .filter(|s| s.before.is_zero())
            .map(|s| (s.column, &s.route))
    }

    /// An exact refutation gives an excess e in native route or resource
    /// units. For m positive contributions at least one must decrease by
    /// e/m. Invert those staircase segments to cover every feasible child.
    pub(super) fn conflict(&self, x: &[Q]) -> Result<BTreeMap<usize, Q>, ProposerError> {
        let mut proposed = Vec::new();
        let mut selected = Vec::new();
        for slice in &self.ladder {
            let units = &x[slice.column];
            if !units.is_positive() {
                continue;
            }
            let take = units
                .mul(&slice.per_unit)
                .sub(&slice.before)
                .min(&slice.route.quantity);
            if take.is_positive() {
                proposed.push(RouteUse {
                    route_id: slice.route.route_id,
                    quantity: take,
                });
                selected.push(slice);
            }
        }
        if proposed.is_empty() {
            return Ok(BTreeMap::new());
        }
        let ids: BTreeSet<_> = self
            .reserved
            .iter()
            .chain(&proposed)
            .map(|u| u.route_id)
            .collect();
        let mut routes = Vec::new();
        let mut resources = BTreeMap::new();
        for id in ids {
            let route = self
                .inventory
                .route_capacity(id)
                .ok_or_else(|| invalid("missing execution route"))?;
            let resource = self
                .inventory
                .resource_capacity(route.resource_id)
                .ok_or_else(|| invalid("missing depth resource"))?;
            resources.insert(resource.id, resource.clone());
            routes.push(route.clone());
        }
        let resources: Vec<_> = resources.into_values().collect();
        let (kind, index, excess) =
            match check_shared_liquidity(&resources, &routes, &self.reserved, &proposed) {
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
        for (slice, used, scale) in participants {
            let reduced = used.sub(&q_div(&share, &scale)?);
            if reduced.is_negative() {
                continue;
            }
            let limit = q_div(&slice.before.add(&reduced), &slice.per_unit)?
                .floored()
                .floor
                .to_q();
            let cap = splits.entry(slice.column).or_insert_with(|| limit.clone());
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
        let inventory = LiquidityInventory::at(fold.folded(), &fold.view().current_utc().unwrap());
        let key = NativeRouteKey {
            origin: "coinbase".into(),
            listing,
            side: Side::Buy,
            price: first.price.clone(),
        };
        let route_id = inventory.route(&key).unwrap().id;
        let half = q_div(&first.qty, &Q::from_u64(2)).unwrap();
        let at_touch = |column| Slice {
            column,
            per_unit: half.clone(),
            before: Q::zero(),
            route: RouteUse {
                route_id,
                quantity: first.qty.clone(),
            },
        };
        let mut depth = Depth {
            inventory: Arc::new(inventory),
            reserved: Arc::new(Vec::new()),
            ladder: vec![at_touch(0), at_touch(1)],
        };
        assert!(depth.conflict(&[Q::one(), Q::one()]).unwrap().is_empty());
        let split = depth.conflict(&[Q::one(), Q::from_u64(2)]).unwrap();
        assert!(split[&0] == Q::zero() && split[&1] == Q::one());
        depth.reserved = Arc::new(vec![RouteUse {
            route_id,
            quantity: half,
        }]);
        assert!(!depth.conflict(&[Q::one(), Q::one()]).unwrap().is_empty());
        assert!(depth.conflict(&[Q::one(), Q::zero()]).unwrap().is_empty());
    }
}
