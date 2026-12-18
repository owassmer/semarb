//! Re-enter the menu on the current balance and remaining native depth.
//! A smaller basket can have different weights after lot rounding. It is
//! a new candidate, never a resize of an already certified decision.
use super::{bind_account, depth, positive, reservation, CashRows};
use crate::outcome::{
    menu::{compute_menu_id, Alternative, Menu},
    world::BankrollState,
    Leg,
};
use exact::{
    amount::Rounding,
    certificate::{Verdict, WitnessKind},
    liquidity::check_shared_liquidity,
    num::{Cmp, Sign, Q},
};
use proposer::{execution::confirmed_tranche, qmath::verdict_to_result};
use std::collections::BTreeMap;

/// The wallet and shared rows use the same reservation basis as assembly.
/// Test tickets at the offered quantity, including any fees and rounding.
fn affordable(cash: &CashRows<'_>, legs: &[Leg]) -> Result<bool, String> {
    let debits = reservation(cash.bankroll, legs)?;
    if debits.is_empty() {
        return Ok(true);
    }
    let mut rows = debits
        .iter()
        .map(|(k, amount)| (cash.pool(*k), amount.clone()))
        .collect::<Vec<_>>();
    for (g, members) in cash.bankroll.shared.iter().enumerate() {
        let mut cost = Q::zero();
        for &(k, ref debit) in &debits {
            if members.contains(&k) {
                cost = cost.add(&debit.mul(&cash.bankroll.pools[k].numeraire_rate));
            }
        }
        if cost.is_positive() {
            rows.push((cash.shared(g).0, cost));
        }
    }
    let constraints = rows
        .iter()
        .map(|(available, debit)| (available, debit))
        .collect::<Vec<_>>();
    confirmed_tranche(&Q::one(), &constraints, true)
        .map(|lots| lots == Q::one())
        .map_err(|e| e.to_string())
}

fn fits(
    cash: &CashRows<'_>,
    menu: &Menu,
    source: &Alternative,
    legs: &[Leg],
) -> Result<bool, String> {
    if !affordable(cash, legs)? {
        return Ok(false);
    }
    let mut uses = Vec::new();
    for (leg, ladder) in legs.iter().zip(&source.route_uses) {
        let mut total = Q::zero();
        for (before, usage) in ladder.prefix(&leg.quantity) {
            total = before.add(&usage.quantity);
            uses.push(usage);
        }
        if total != leg.quantity {
            return Ok(false);
        }
    }
    let (resources, routes) = depth::capacities(&menu.inventory, &menu.reserved_uses, &uses)
        .map_err(|e| e.to_string())?;
    match check_shared_liquidity(&resources, &routes, &menu.reserved_uses, &uses) {
        Verdict::Established { .. } => Ok(true),
        Verdict::Refuted {
            kind: WitnessKind::LiquidityRouteCapacity | WitnessKind::LiquidityResourceCapacity,
            ..
        } => Ok(false),
        verdict @ (Verdict::Refuted { .. } | Verdict::Rejected { .. }) => {
            verdict_to_result(verdict)
                .map(|_| true)
                .map_err(|e| e.to_string())
        }
    }
}

fn first(
    cash: &CashRows<'_>,
    menu: &Menu,
    source: &Alternative,
) -> Result<Option<Alternative>, String> {
    if source.route_uses.len() != source.legs.len() {
        return Err("basket lacks a complete native ladder".into());
    }
    let mut legs = source.legs.clone();
    for leg in &mut legs {
        bind_account(cash.bankroll, leg)?;
    }
    if fits(cash, menu, source, &legs)? {
        return Ok(None);
    }
    // The longest lot count is the integer coordinate. At each step
    // include the matching prefix of *every* leg, rounding upward so
    // the first lot of a hedge is never dropped. Both cumulative prefix
    // loads and native reservation bounds grow with this coordinate.
    let mut largest = Q::zero();
    for (leg, lot) in legs.iter().zip(&source.lots) {
        largest = largest.max(&leg.quantity.over(Sign::Pos, lot));
    }
    let count = positive(&largest)?;
    let mut high = largest;
    let mut low = Q::zero();
    let mut found = None;
    let two = positive(&Q::from_u64(2))?;
    while low.add(&Q::one()).compare(&high) == Cmp::Less {
        let mid = low.add(&high).over(Sign::Pos, &two).floored().floor.to_q();
        for ((leg, full), lot) in legs.iter_mut().zip(&source.legs).zip(&source.lots) {
            let target = full.quantity.mul(&mid).over(Sign::Pos, &count);
            leg.quantity = Rounding::Up.apply(lot, &target);
        }
        if fits(cash, menu, source, &legs)? {
            low = mid;
            found = Some(legs.clone());
        } else {
            high = mid;
        }
    }
    let Some(legs) = found else { return Ok(None) };
    // The existing column already supplies every integral multiple of
    // its primitive basket. Add only a genuinely new lot direction.
    let (unit, _) = super::unit_of(&source.legs, &source.lots)?;
    if unit
        .iter()
        .zip(&legs)
        .all(|(u, l)| u.quantity.mul(&legs[0].quantity) == l.quantity.mul(&unit[0].quantity))
    {
        return Ok(None);
    }
    if source.sequential {
        Alternative::sequential_orders(
            source.kind,
            legs,
            source.lots.clone(),
            source.route_uses.clone(),
        )
    } else {
        Alternative::orders(
            source.kind,
            legs,
            source.lots.clone(),
            source.route_uses.clone(),
        )
    }
    .map(Some)
}

pub(in crate::outcome) fn offer(
    menus: &mut [Menu],
    bankroll: &BankrollState,
    refusals: &mut BTreeMap<String, u64>,
    admits: impl Fn(&Leg) -> bool,
) -> Result<(), String> {
    offer_slots(menus, 0..menus.len(), bankroll, refusals, admits)
}

pub(in crate::outcome) fn offer_slots(
    menus: &mut [Menu],
    slots: impl IntoIterator<Item = usize>,
    bankroll: &BankrollState,
    refusals: &mut BTreeMap<String, u64>,
    admits: impl Fn(&Leg) -> bool,
) -> Result<(), String> {
    let mut standing = Vec::new();
    let mut visited = 0;
    let mut added = 0;
    for slot in slots {
        if menus[slot].alternatives.baskets().is_empty() {
            continue;
        }
        if standing.is_empty() {
            standing = vec![Q::zero(); bankroll.pools.len()];
            for order in menus.iter().flat_map(|m| &m.working) {
                let mut leg = order.leg.clone();
                bind_account(bankroll, &mut leg)?;
                for (k, debit) in reservation(bankroll, &[leg])? {
                    standing[k] = standing[k].add(&debit);
                }
            }
        }
        let cash = CashRows {
            bankroll,
            standing: &standing,
        };
        let menu = &mut menus[slot];
        let mut extra = Vec::new();
        for &id in menu.alternatives.baskets() {
            visited += 1;
            match first(&cash, menu, &menu.alternatives[id]) {
                Ok(Some(a)) => {
                    let (unit, _) = super::unit_of(&a.legs, &a.lots)?;
                    if a.legs.iter().chain(&unit).all(&admits) {
                        extra.push(a);
                    } else {
                        *refusals
                            .entry("tranche: native lot or order conditions".into())
                            .or_default() += 1;
                    }
                }
                Ok(None) => {}
                Err(e) => *refusals.entry(format!("tranche: {e}")).or_default() += 1,
            }
        }
        if !extra.is_empty() {
            let mut seen = menu
                .alternatives
                .iter()
                .map(Alternative::id)
                .collect::<std::collections::BTreeSet<_>>();
            extra.retain(|a| seen.insert(a.id()));
            if !extra.is_empty() {
                added += extra.len();
                menu.alternatives.extend(extra);
                menu.id =
                    compute_menu_id(menu.cut, &menu.chain, &menu.numeraire, &menu.alternatives);
            }
        }
    }
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        eprintln!("tranche baskets={visited} new_directions={added}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{
        menu::{ActKind, MenuState, RouteLadder},
        tests::{decision::one_take, eth_market},
    };
    use exact::{
        liquidity::RouteUse,
        schema::{BookExtent, BookLevel, Side},
    };
    use std::sync::Arc;
    use view::liquidity::{LiquidityInventory, NativeRouteKey};

    #[test]
    fn coprime_basket_reprices_only_at_covered_cash_and_unreserved_depth() {
        let (mut scoped, bankroll, buy) = one_take(5);
        let (f, listing, _, _, lot, ask, bid) = eth_market();
        let mut folded = f.folded().clone();
        let records: Vec<serde_json::Value> =
            serde_json::from_str(include_str!("../eth_leg.json")).unwrap();
        let body: serde_json::Value =
            serde_json::from_str(records[0]["body"].as_str().unwrap()).unwrap();
        let size = |name: &str| {
            intake::forecast::number(body["markets"][0][name].as_str().unwrap()).unwrap()
        };
        let offered = size("yes_ask_size_fp");
        let wanted = size("yes_bid_size_fp");
        let menu = &mut scoped.menus[0];
        folded.market.snapshot(
            "kalshi",
            1,
            &listing,
            BookExtent::Full,
            &[BookLevel {
                price: bid.clone(),
                qty: wanted.clone(),
            }],
            &[BookLevel {
                price: ask.clone(),
                qty: offered.clone(),
            }],
            None,
            view::OriginState {
                epoch: 0,
                in_maintenance: false,
            },
            false,
            None,
            1,
            menu.at,
            None,
        );
        let state = MenuState::recorded_market(&folded, &listing, &bankroll);
        let inventory = LiquidityInventory::at(&folded, &menu.now);
        let route = |side, price| {
            inventory
                .route(&NativeRouteKey {
                    origin: "kalshi".into(),
                    listing: listing.clone(),
                    side,
                    price,
                })
                .unwrap()
                .id
        };
        let ask_id = route(Side::Buy, ask);
        let bid_id = route(Side::Sell, bid.clone());
        let mut sell = buy.with_quantity(lot.to_q().mul(&Q::from_u64(3))).unwrap();
        sell.side = Side::Sell;
        sell.limit = bid;
        let source = Alternative::orders(
            ActKind::CoupledBasket,
            vec![buy.in_account("control"), sell.in_account("control")],
            vec![lot.clone(), lot.clone()],
            vec![
                RouteLadder::single(ask_id, offered.clone()),
                RouteLadder::single(bid_id, wanted),
            ],
        )
        .unwrap();
        assert!(super::super::unit_of(&source.legs, &source.lots).unwrap().1 == Q::one());
        menu.inventory = Arc::new(inventory.into());
        menu.alternatives = vec![Alternative::hold(), source.clone()].into();
        let cost = |a, b| {
            let legs = source
                .legs
                .iter()
                .zip([a, b])
                .map(|(leg, q)| leg.with_quantity(lot.to_q().mul(&Q::from_u64(q))).unwrap())
                .collect::<Vec<_>>();
            reservation(&bankroll, &legs).unwrap()[0].1.clone()
        };
        let early = cost(2, 2);
        let later = cost(4, 3);
        let full = cost(5, 3);
        assert!(early.compare(&later) == Cmp::Less && later.compare(&full) == Cmp::Less);
        let read = |cash: Q, used: Q| {
            let mut funds = bankroll.clone();
            funds.pools[0].available_cash = cash;
            let mut next = Menu::build(
                menu.cut,
                menu.at,
                menu.now.clone(),
                menu.chain,
                menu.numeraire.clone(),
                menu.domain.clone(),
                menu.inventory.clone(),
                Arc::new(Vec::new()),
                menu.alternatives.clone(),
                Vec::new(),
                Vec::new(),
            )
            .unwrap();
            if used.is_positive() {
                next.reserved_uses = Arc::new(vec![RouteUse {
                    route_id: ask_id,
                    quantity: used,
                }]);
            }
            let mut refusals = BTreeMap::new();
            offer(
                std::slice::from_mut(&mut next),
                &funds,
                &mut refusals,
                |leg| state.admits_take(leg),
            )
            .unwrap();
            assert!(refusals.is_empty());
            next
        };
        let first = read(early.clone(), Q::zero());
        assert_eq!(first.alternatives.len(), 3);
        assert!(first.alternatives[2].legs[0].quantity == lot.to_q().mul(&Q::from_u64(2)));
        assert_eq!(read(early, Q::zero()).id, first.id);
        let second = read(later.clone(), Q::zero());
        assert!(second.alternatives[2].legs[0].quantity == lot.to_q().mul(&Q::from_u64(4)));
        assert_ne!(first.id, second.id);
        assert_eq!(read(later.clone(), offered.clone()).alternatives.len(), 2);
        let partial = read(later, offered.sub(&lot.to_q()));
        assert!(partial.alternatives[2].legs[0].quantity == lot.to_q());
        assert_eq!(read(Q::zero(), Q::zero()).alternatives.len(), 2);
        assert_eq!(read(full, Q::zero()).alternatives.len(), 2);
        state.check_dispatch(&scoped, &bankroll);
        // Same funded comparison with and without the new direction. Use
        // the conditional read control, never a future release as credit.
        use crate::outcome::joint::{assemble, decide, orders};
        let mut released = bankroll.clone();
        released.pools[0].available_cash = cost(4, 3);
        let evidence = crate::outcome::tests::decision::edge(&second.alternatives[2].legs[0]);
        let compare = |portfolio: &crate::outcome::menu::Scoped| {
            let joint = assemble(portfolio, &released, &evidence, &BTreeMap::new()).unwrap();
            let decision = decide(&joint).unwrap();
            assert!(joint.shared_depth_available(&decision.units).unwrap());
            orders(&joint, &decision)
                .unwrap()
                .0
                .into_iter()
                .map(|(_, _, leg)| leg.quantity)
                .collect::<Vec<_>>()
        };
        assert!(compare(&scoped).is_empty());
        scoped.menus[0] = second;
        let sent = compare(&scoped);
        assert!(
            sent == [
                lot.to_q().mul(&Q::from_u64(4)),
                lot.to_q().mul(&Q::from_u64(3))
            ]
        );
        assert!(compare(&scoped) == sent);
    }
}
