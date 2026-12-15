//! Extend any law of the retained problem with one deterministic settlement
//! and fill pattern per independent, inventory-free claim. Every forced fill
//! must lose or tie at that SAME settlement. An unconstrained order can
//! remain unfilled, but a possible nonpositive singleton fill must also
//! refute strict structural surplus. No draw, route or reward may finance
//! another action by taking one of these columns.
use super::{
    BankrollState, Budget, BuildError, Column, CredalSet, Debits, Key, Law, Menu, Scoped, Q,
};
use crate::outcome::{credal::OrderRef, menu::least_role_course, observation::ConditionalLaw, Due};
use exact::schema::Side;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Clone, Copy)]
pub(super) struct Requirements {
    coupled: bool,
    buy: bool,
    sell: bool,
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
    pub active: &'a CredalSet,
    pub branches: &'a [ConditionalLaw],
}

impl Family<'_> {
    pub fn index<'a>(
        &'a self,
        scoped: &'a Scoped,
        budget: &Budget<'_>,
    ) -> Result<BTreeMap<&'a Key, Requirements>, BuildError> {
        let mut seen = BTreeSet::new();
        let mut rows = BTreeMap::<&Key, Requirements>::new();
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
        for law in &self.active.laws {
            budget.check()?;
            restrictions(law, |key, side| {
                let row = rows.entry(key).or_default();
                match side {
                    Some(true) => row.buy = true,
                    Some(false) => row.sell = true,
                    None => row.coupled = true,
                }
            });
        }
        Ok(rows)
    }
}

pub(super) struct Witness {
    pub world: usize,
    pub fills: Requirements,
    pub columns: usize,
}

pub(super) type Projection = BTreeMap<Key, Witness>;

pub(super) fn check(law: &Law, projection: &Projection) -> Result<bool, BuildError> {
    let mut projected = false;
    let mut valid = true;
    restrictions(law, |key, side| {
        if let Some(witness) = projection.get(key) {
            projected = true;
            valid &= match side {
                None => false,
                Some(true) => witness.fills.buy,
                Some(false) => witness.fills.sell,
            };
        }
    });
    if !valid {
        return Err("pricing law outside the projected family".into());
    }
    Ok(projected)
}

pub(super) fn witness(
    menu: &Menu,
    columns: &[(usize, Column, Debits)],
    bankroll: &BankrollState,
    rules: &BTreeMap<&Key, Requirements>,
    budget: &Budget<'_>,
) -> Result<Option<Witness>, BuildError> {
    let [claim] = menu.domain.claims.as_slice() else {
        return Ok(None);
    };
    if !menu.holdings.is_empty()
        || !menu.working.is_empty()
        || columns.is_empty()
        || !menu.reserved_uses.is_empty()
        || columns.len() + 1 != menu.alternatives.len()
    {
        return Ok(None);
    }
    let fills = match rules.get(&claim.listing) {
        Some(row) => *row,
        None => Requirements::default(),
    };
    if fills.coupled {
        return Ok(None);
    }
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
        fills,
        columns: columns.len(),
    }))
}
