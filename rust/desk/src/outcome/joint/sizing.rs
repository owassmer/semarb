//! Project evidence onto executable order sizes before pricing the portfolio.
use super::{
    floor_units, positive, unit_of, BankrollState, Cmp, Column, CredalSet, Law, Leg, Part, Rows,
    Sign, Source, Q,
};
use crate::outcome::menu::Alternative;
use exact::liquidity::RouteUse;

/// For a fixed order and arrival, F(large) implies F(small). To transfer a lower bound
/// the measured event must imply the proposed one. For an upper bound the implication
/// reverses. A miss reverses it again. Check the entire interval the solver can submit.
pub(super) fn applies(part: &Part, leg: &Leg, units: &Q, lower: bool) -> bool {
    if !part.order.same_order(leg) {
        return false;
    }
    match part.filled {
        None => true,
        Some(filled) if filled == lower => {
            leg.quantity.mul(units).compare(&part.order.quantity) != Cmp::Greater
        }
        Some(_) => leg.quantity.compare(&part.order.quantity) != Cmp::Less,
    }
}

/// A sweep is concatenated in leg order, each leg in price priority. A shorter sweep
/// takes a prefix of *each* leg, never a pro rata share of the distant levels.
pub(super) fn depth(alt: &Alternative, submitted: &[Leg]) -> Result<Vec<RouteUse>, String> {
    let mut routes = alt.route_uses.iter();
    let mut used = Vec::new();
    for (full, order) in alt.legs.iter().zip(submitted) {
        if !full.mode.immediate() || full.venue().is_none() {
            continue;
        }
        if alt.route_uses.is_empty() && full.entry.is_none() {
            // A directly constructed order has no displayed book attached.
            continue;
        }
        let mut displayed = full.quantity.clone();
        let mut need = order.quantity.clone();
        while displayed.is_positive() {
            let slice = routes.next().ok_or("incomplete sweep")?;
            if !slice.quantity.is_positive() || slice.quantity.compare(&displayed) == Cmp::Greater {
                return Err("a liquidity slice crosses the end of its order".into());
            }
            displayed = displayed.sub(&slice.quantity);
            if need.is_positive() {
                let quantity = slice.quantity.min(&need);
                need = need.sub(&quantity);
                used.push(RouteUse {
                    route_id: slice.route_id,
                    quantity,
                });
            }
        }
        if need.is_positive() {
            return Err("an order exceeds its sweep".into());
        }
    }
    if routes.next().is_some() {
        return Err("a liquidity slice has no order".into());
    }
    Ok(used)
}

/// A size breakpoint is in common basket units, never in units of just its first leg.
/// Keep a scalable column up to the largest supported size and fixed alternatives at
/// smaller evidence breakpoints. Only one of these orders may be sent.
pub(super) fn candidates(
    alt: &Alternative,
    source: Source,
    credal: &CredalSet,
    bankroll: &BankrollState,
) -> Result<Vec<Column>, String> {
    let (unit, mut maximum) = unit_of(&alt.legs, &alt.lots)?;
    let mut minimum = Q::one();
    for ((leg, lot), full) in unit.iter().zip(&alt.lots).zip(&alt.legs) {
        if let Some(entry) = &leg.entry {
            let range = entry.lots(lot, &leg.limit, &full.quantity)?;
            let size = positive(&leg.quantity)?;
            let count = |lots: &Q| lot.to_q().mul(lots).over(Sign::Pos, &size);
            minimum = minimum.max(&count(&range.first));
            maximum = maximum.min(&floor_units(&count(&range.last)));
        }
    }
    let passive = unit.iter().any(|leg| !leg.mode.immediate());
    let mut sizes = Vec::new();
    for law in &credal.laws {
        let Law::Event {
            parts,
            lower,
            upper,
        } = law
        else {
            continue;
        };
        if lower.is_zero() && *upper == Q::one() {
            continue;
        }
        for part in parts.iter().filter(|p| p.filled.is_some()) {
            for leg in &unit {
                if !part.order.same_order(leg) {
                    continue;
                }
                let read = part
                    .order
                    .quantity
                    .over(Sign::Pos, &positive(&leg.quantity)?);
                let size = floor_units(&read).min(&maximum);
                if size.compare(&minimum) != Cmp::Less && !sizes.contains(&size) {
                    sizes.push(size);
                }
            }
        }
    }
    if sizes.is_empty() {
        return Err("no fill evidence at an admissible order size".into());
    }
    // An attractive smaller read can itself exceed available cash. Offer the
    // affordable prefix as well. Leave the scalable cap independent of the cash
    // row, whose dual measures the opportunity cost of capital.
    let largest = sizes.iter().fold(Q::zero(), |m, q| m.max(q));
    sizes.sort_by(|a, b| match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    });
    if sizes.len() > 1 && !passive {
        let mut affordable = largest.clone();
        for (debit, pool) in super::reservation(bankroll, &unit)?
            .iter()
            .zip(&bankroll.pools)
        {
            if debit.is_positive() {
                let free = pool.available_cash.sub(&pool.maintenance_floor);
                affordable = affordable.min(&floor_units(&free.over(Sign::Pos, &positive(debit)?)));
            }
        }
        for size in &mut sizes {
            if *size != largest {
                *size = size.min(&affordable);
            }
        }
        sizes.retain(|size| size.compare(&minimum) != Cmp::Less);
        sizes.dedup();
    }
    let mut result = Vec::new();
    for size in sizes {
        let full = unit
            .iter()
            .map(|leg| leg.with_quantity(leg.quantity.mul(&size)))
            .collect::<Result<Vec<_>, _>>()?;
        let levels = depth(alt, &full)?;
        // Scaling a sweep across levels changes its mix. Scaling a resting bid changes
        // both its fill ceiling and eligibility for rewards. Price these at exact size.
        let scalable = !passive
            && minimum == Q::one()
            && size == largest
            && levels.len()
                <= unit
                    .iter()
                    .filter(|leg| leg.mode.immediate() && leg.venue().is_some())
                    .count();
        let (orders, units) = if scalable {
            (unit.clone(), size)
        } else {
            (full, Q::one())
        };
        result.push(Column {
            source: source.clone(),
            kind: alt.kind,
            unit: orders,
            units,
            hold: Q::zero(),
        });
    }
    Ok(result)
}

/// Different sizes, a standalone take and a basket can all cite the same arrival.
/// An order at one limit can only use that opportunity once. Keep at most one scalable
/// column per order. Every other column that uses it is a single fixed-size choice.
/// Then one unit of any fixed choice exhausts this row even after integer rounding.
pub(super) fn exclusive(rows: &mut Rows, columns: &mut [Column]) -> Result<(), String> {
    let mut uses = std::collections::BTreeMap::new();
    for (c, column) in columns.iter_mut().enumerate() {
        if !matches!(column.source, Source::Menu { .. }) {
            continue;
        }
        let mut shared = false;
        for leg in &column.unit {
            let key = crate::outcome::credal::OrderRef::of(leg);
            let (scalable, indices) = uses
                .entry((
                    key.origin,
                    key.listing,
                    key.buy,
                    key.immediate,
                    key.post_only,
                    key.limit,
                ))
                .or_insert_with(|| (false, Vec::new()));
            if indices.last() == Some(&c) {
                return Err("the same order occurs twice in a basket".into());
            }
            indices.push(c);
            shared |= *scalable;
            *scalable |= column.units != Q::one();
        }
        if shared && column.units != Q::one() {
            for leg in &mut column.unit {
                *leg = leg.with_quantity(leg.quantity.mul(&column.units))?;
            }
            column.units = Q::one();
        }
    }
    let mut distinct = std::collections::BTreeSet::new();
    for (_, indices) in uses.into_values() {
        if indices.len() <= 1 || !distinct.insert(indices.clone()) {
            continue;
        }
        let r = rows.row(Q::one());
        for c in indices {
            rows.add(
                r,
                c,
                Q::one().over(Sign::Pos, &positive(&columns[c].units)?),
            );
        }
    }
    Ok(())
}

/// Distinct limits can all execute. A working exit still encumbers the position until
/// its cancellation is confirmed, just as a working bid encumbers cash.
pub(super) fn exits(rows: &mut Rows, columns: &[Column], bankroll: &BankrollState) {
    let mut limits = std::collections::BTreeMap::new();
    for (c, column) in columns.iter().enumerate() {
        if !matches!(column.source, Source::Menu { .. }) {
            continue;
        }
        for leg in column.unit.iter().filter(|leg| leg.closing) {
            let key = (
                &leg.origin,
                &leg.listing,
                &leg.account,
                leg.side == exact::schema::Side::Buy,
            );
            let r = *limits.entry(key).or_insert_with(|| {
                let held = bankroll
                    .holdings
                    .iter()
                    .filter(|h| {
                        h.origin == leg.origin
                            && leg
                                .account
                                .as_ref()
                                .is_none_or(|account| *account == h.account)
                            && h.holding.listing == leg.listing
                            && h.holding.side != leg.side
                    })
                    .fold(Q::zero(), |q, h| q.add(&h.holding.quantity));
                let standing = columns
                    .iter()
                    .filter(|col| matches!(col.source, Source::Working { .. }))
                    .flat_map(|col| &col.unit)
                    .filter(|o| {
                        o.closing
                            && o.origin == leg.origin
                            && (leg.account.is_none() || o.account == leg.account)
                            && o.listing == leg.listing
                            && o.side == leg.side
                    })
                    .fold(Q::zero(), |q, o| q.add(&o.quantity));
                rows.row(held.sub(&standing))
            });
            rows.add(r, c, leg.quantity.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{credal::OrderRef, tests::decision::one_take};

    #[test]
    fn event_bounds_match_set_inclusion_for_every_depth_on_a_small_grid() {
        let (_, _, leg) = one_take(1);
        // Enumerate displayed liquidity directly. Each possible event changes only at
        // one of these sizes, including the empty book and the full order.
        for first in 1..=4 {
            let unit = leg.with_quantity(Q::from_u64(first)).unwrap();
            for count in 1..=4 {
                for read in 1..=5 {
                    for filled in [true, false] {
                        let part = Part {
                            order: OrderRef::of(&leg.with_quantity(Q::from_u64(read)).unwrap()),
                            filled: Some(filled),
                            paid: Some(true),
                        };
                        for lower in [true, false] {
                            let implied = (1..=count).all(|n| {
                                (0..=16).all(|depth| {
                                    let measured = (depth >= read) == filled;
                                    let sent = (depth >= first * n) == filled;
                                    if lower {
                                        !measured || sent
                                    } else {
                                        !sent || measured
                                    }
                                })
                            });
                            assert_eq!(applies(&part, &unit, &Q::from_u64(count), lower), implied);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_shorter_basket_sweeps_each_leg_from_its_own_best_price() {
        let (scoped, _, first) = one_take(500);
        let mut second = first.with_quantity(Q::from_u64(10)).unwrap();
        second.side = crate::outcome::opposite(first.side);
        let lot = &scoped.menus[0].alternatives[1].lots[0];
        let slice = |route_id, qty| RouteUse {
            route_id,
            quantity: Q::from_u64(qty),
        };
        let alt = Alternative::orders(
            super::super::ActKind::CoupledBasket,
            vec![first.clone(), second.clone()],
            vec![lot.clone(), lot.clone()],
            vec![slice(1, 2), slice(2, 3), slice(3, 8), slice(4, 2)],
        )
        .unwrap();
        let scaled = [
            first.with_quantity(Q::from_u64(3)).unwrap(),
            second.with_quantity(Q::from_u64(6)).unwrap(),
        ];
        assert!(depth(&alt, &scaled).unwrap() == vec![slice(1, 2), slice(2, 1), slice(3, 6)]);
    }
}
