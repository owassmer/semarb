//! Extend any law of the retained problem with one deterministic settlement
//! and fill pattern per independent, inventory-free claim. Every forced fill
//! must lose or tie at that SAME settlement. An unconstrained order can
//! remain unfilled, but a possible nonpositive singleton fill must also
//! refute strict structural surplus. No draw, route or reward may finance
//! another action by taking one of these columns.
use super::{
    BankrollState, Budget, BuildError, Column, Debits, Key, Law, LawBook, Menu, Scoped, Q,
};
use crate::outcome::{credal::OrderRef, menu::least_role_course, observation::ConditionalLaw, Due};
use crate::outcome::{
    menu::Orders,
    world::{PoolAccount, WorldGrid},
};
use exact::schema::Side;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Weak};

#[derive(Default, Clone, Copy, PartialEq, Eq)]
pub(super) struct Requirements {
    coupled: bool,
    buy: bool,
    sell: bool,
}

impl Requirements {
    pub(super) fn include(&mut self, other: Self) {
        self.coupled |= other.coupled;
        self.buy |= other.buy;
        self.sell |= other.sell;
    }
}

fn restrictions<'a>(law: &'a Law, mut visit: impl FnMut(&'a Key, Option<bool>)) {
    let valid = |lower: &Q| !lower.is_negative() && !lower.sub(&Q::one()).is_positive();
    let force = |order: &'a OrderRef| (&order.listing, Some(order.buy));
    match law {
        Law::World { at, .. } => {
            for (_, key, _) in at {
                visit(key, None);
            }
        }
        Law::Rows { claims, .. } => {
            for key in claims {
                visit(key, None);
            }
        }
        Law::Combination { output, legs, .. } => {
            visit(output, None);
            for (key, _) in legs {
                visit(key, None);
            }
        }
        Law::Accrual(credit) => visit(&credit.order.listing, None),
        Law::Contact { order, .. } => visit(&order.listing, None),
        Law::ConditionalFill { order, lower, .. } if valid(lower) => {
            let (key, side) = force(order);
            visit(key, side);
        }
        Law::ConditionalFill { order, .. } => visit(&order.listing, None),
        Law::Event {
            parts,
            lower,
            upper,
        } => {
            for part in parts {
                if parts.len() == 1
                    && part.filled == Some(true)
                    && part.paid.is_none()
                    && valid(lower)
                    && *upper == Q::one()
                {
                    let (key, side) = force(&part.order);
                    visit(key, side);
                } else {
                    visit(&part.order.listing, None);
                }
            }
        }
    }
}

pub(super) struct Family<'a> {
    pub active: &'a LawBook<'a>,
    pub branches: &'a [ConditionalLaw],
}

impl Family<'_> {
    pub fn index<'a>(
        &'a self,
        scoped: &'a Scoped,
        budget: &Budget<'_>,
    ) -> Result<BTreeMap<&'a Key, Requirements>, BuildError> {
        let mut seen = BTreeSet::new();
        let mut rows = self.active.requirements().clone();
        for menu in &scoped.menus {
            budget.check()?;
            for claim in &menu.domain.claims {
                if !seen.insert(&claim.listing) {
                    rows.entry(&claim.listing).or_default().coupled = true;
                }
            }
        }
        for branch in self.branches {
            budget.check()?;
            for (_, key) in &branch.claims {
                rows.entry(key).or_default().coupled = true;
            }
        }
        Ok(rows)
    }
}

#[derive(Clone)]
pub(super) struct Witness {
    pub world: usize,
    pub columns: usize,
}

pub(super) type Projection = BTreeMap<Key, Witness>;

pub(super) fn record<'a>(law: &'a Law, rows: &mut BTreeMap<&'a Key, Requirements>) {
    restrictions(law, |key, side| {
        let row = rows.entry(key).or_default();
        match side {
            Some(true) => row.buy = true,
            Some(false) => row.sell = true,
            None => row.coupled = true,
        }
    });
}

/// The same native orders and structural grid give the same fee-inclusive
/// witness for every nonnegative price of capital. Weak references exclude
/// reused addresses without retaining retired market data.
pub(super) struct Cached {
    orders: Vec<Weak<Orders>>,
    grid: Weak<WorldGrid>,
    pools: Arc<[PoolAccount]>,
    numeraire: Key,
    requirements: Requirements,
    scale: super::PosQ,
    tick: Option<Q>,
    proof: Witness,
}

fn requirements(menu: &Menu, rules: &BTreeMap<&Key, Requirements>) -> Option<Requirements> {
    let [claim] = menu.domain.claims.as_slice() else {
        return None;
    };
    if !menu.holdings.is_empty() || !menu.working.is_empty() || !menu.reserved_uses.is_empty() {
        return None;
    }
    let row = match rules.get(&claim.listing) {
        Some(row) => *row,
        None => Requirements::default(),
    };
    (!row.coupled).then_some(row)
}

pub(super) fn reuse(
    menu: &Menu,
    rules: &BTreeMap<&Key, Requirements>,
    bankroll: &BankrollState,
    scale: &super::PosQ,
) -> Option<(Witness, Option<Q>)> {
    let first = menu.alternatives.get(1)?;
    let cached = first.compiled()?.projection.get()?;
    let required = requirements(menu, rules)?;
    let claim = &menu.domain.claims[0];
    let leg = first.legs.first()?;
    if required != cached.requirements
        || claim.origin != leg.origin
        || claim.listing != leg.listing
        || cached.numeraire != bankroll.numeraire
        || !cached.grid.ptr_eq(&menu.domain.grid_identity())
        || &cached.scale != scale
        || cached.pools.as_ref() != bankroll.pools.as_slice()
        || cached.orders.len() + 1 != menu.alternatives.len()
        || menu.alternatives[0].kind != super::ActKind::Hold
        || !cached
            .orders
            .iter()
            .zip(&menu.alternatives[1..])
            .all(|(old, alt)| old.ptr_eq(&alt.identity()))
    {
        return None;
    }
    Some((cached.proof.clone(), cached.tick.clone()))
}

pub(super) fn remember(
    menu: &Menu,
    rules: &BTreeMap<&Key, Requirements>,
    pools: &Arc<[PoolAccount]>,
    numeraire: &Key,
    scale: &super::PosQ,
    proof: &Witness,
    tick: &Option<Q>,
) {
    let Some(order) = menu.alternatives[1].compiled() else {
        return;
    };
    order.projection.get_or_init(|| {
        Box::new(Cached {
            orders: menu.alternatives[1..]
                .iter()
                .map(|alt| alt.identity())
                .collect(),
            grid: menu.domain.grid_identity(),
            pools: pools.clone(),
            numeraire: numeraire.clone(),
            requirements: requirements(menu, rules).expect("projected independent scope"),
            scale: scale.clone(),
            tick: tick.clone(),
            proof: proof.clone(),
        })
    });
}

pub(super) fn witness(
    menu: &Menu,
    columns: &[(usize, Column, Debits)],
    bankroll: &BankrollState,
    rules: &BTreeMap<&Key, Requirements>,
    budget: &Budget<'_>,
) -> Result<Option<Witness>, BuildError> {
    let Some(fills) = requirements(menu, rules) else {
        return Ok(None);
    };
    if columns.is_empty() || columns.len() + 1 != menu.alternatives.len() {
        return Ok(None);
    }
    let claim = &menu.domain.claims[0];
    let mut possible = vec![true; menu.domain.worlds.len()];
    for (_, column, debits) in columns {
        budget.check()?;
        let [leg] = column.unit.as_slice() else {
            return Ok(None);
        };
        if leg.closing
            || leg.quote.is_some()
            || leg.settlement().is_none()
            || leg.origin != claim.origin
            || leg.listing != claim.listing
            || leg.asset()? != bankroll.numeraire
            || debits.iter().any(|(k, _)| {
                let pool = &bankroll.pools[*k];
                pool.available_cash
                    .sub(&pool.maintenance_floor)
                    .is_negative()
            })
        {
            return Ok(None);
        }
        let forced = if leg.side == Side::Buy {
            fills.buy
        } else {
            fills.sell
        };
        let mut refuted = false;
        for (w, world) in menu.domain.worlds.iter().enumerate() {
            budget.check()?;
            if forced && !possible[w] {
                continue;
            }
            let resolution = super::resolution_of(&menu.domain, world, leg)?;
            let (flows, _) = least_role_course(leg, &leg.quantity, &resolution)?;
            // Upper envelope at every nonnegative shadow rate: execution
            // posts now, positive settlement cannot exceed face, and
            // negative settlement can at most vanish.
            let mut upper = Q::zero();
            for flow in flows {
                if flow.asset != bankroll.numeraire {
                    return Ok(None);
                }
                if !matches!(flow.due, Due::Settlement(_)) || flow.amount.is_positive() {
                    upper = upper.add(&flow.amount);
                }
            }
            if upper.is_positive() {
                if forced {
                    possible[w] = false;
                }
            } else {
                refuted = true;
                if !forced {
                    break;
                }
            }
        }
        if !refuted {
            return Ok(None);
        }
    }
    Ok(possible.iter().position(|&yes| yes).map(|world| Witness {
        world,
        columns: columns.len(),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{
        joint::{LawBook, PricingCut},
        menu::Alternative,
        tests::decision::one_take,
    };

    #[test]
    fn recorded_projection_rechecks_orders_evidence_and_capital() {
        let (mut scoped, mut funds, leg) = one_take(10);
        let alt = &mut scoped.menus[0].alternatives[1];
        let bound = leg.clone().in_account(&funds.pools[0].account);
        *alt = Alternative::orders(alt.kind, vec![bound], alt.lots.clone(), Vec::new()).unwrap();
        let base = LawBook::new(&[], &[]);
        let cut = PricingCut::for_family(&scoped, &funds, &base, &[]);
        let joint = cut
            .assemble_bounded(&base, &BTreeMap::new(), None)
            .unwrap()
            .unwrap();
        let rules = BTreeMap::new();
        let scale = &joint.wealth_scale;
        let menu = &scoped.menus[0];
        let (proof, tick) = reuse(menu, &rules, &funds, scale).unwrap();
        assert_eq!(Some(proof.world), joint.adverse_world(&leg.listing));
        assert!(tick == Some(joint.precision.clone()));
        let coupled = BTreeMap::from([(
            &leg.listing,
            Requirements {
                coupled: true,
                ..Default::default()
            },
        )]);
        assert!(reuse(menu, &coupled, &funds, scale).is_none());
        let prior = funds.pools[0].available_cash.clone();
        funds.pools[0].available_cash = Q::zero();
        assert!(reuse(menu, &rules, &funds, scale).is_none());
        funds.pools[0].available_cash = prior;
        scoped.menus[0].alternatives[1].legs[0].limit = Q::zero();
        assert!(reuse(&scoped.menus[0], &rules, &funds, scale).is_none());
    }
}
