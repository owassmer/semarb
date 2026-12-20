//! A common fixing is established by System One, never by similar names,
//! prices or timestamps. Index its complete ordinary joint assignments by
//! ordinal. A closed run of identical awards is one strip over that index.
//! This is a proposal only: the actual orders retain all world, fill,
//! fee, tail and funding checks in the joint comparison.
use super::*;
use crate::outcome::world::RuleBasisTag;
use exact::payout::{End, Interval};
use proposer::interval_cover::{self, GridCover, Limit, Problem, Strip};

type Lots = BTreeMap<u64, Q>;
type Group = (usize, Key);
struct Cached {
    program: Problem,
    lots: Lots,
    full: GridCover,
    conditional: Option<GridCover>,
}

#[derive(Default)]
pub(in crate::outcome) struct Memo(std::sync::Mutex<BTreeMap<Group, Arc<Cached>>>);

impl Memo {
    fn solve(&self, group: Group, program: Problem, lots: Lots) -> Result<(Arc<Cached>, bool), String> {
        let prior = self.0.lock().map_err(|_| "interval cache")?.get(&group).cloned();
        if let Some(old) = prior.filter(|v| v.program == program && v.lots == lots) {
            return Ok((old, true));
        }
        let checked = |p: &Problem| -> Result<GridCover, String> {
            let cover = interval_cover::solve_grid(p, &lots).map_err(|e| e.to_string())?;
            interval_cover::verify_grid(p, &lots, &cover).map_err(|e| e.to_string())?;
            Ok(cover)
        };
        let full = checked(&program)?;
        // Independent voids can rule out strict improvement in every
        // completion. An ordinary optimum still competes against holding
        // in the original world set. It establishes no structural surplus.
        let conditional = if full.lower.is_zero() && !program.exceptions.is_empty() {
            let mut ordinary = program.clone();
            ordinary.exceptions.clear();
            Some(checked(&ordinary)?)
        } else {
            None
        };
        let current = Arc::new(Cached { program, lots, full, conditional });
        self.0.lock().map_err(|_| "interval cache")?.insert(group, current.clone());
        Ok((current, false))
    }
}

fn band(first: usize, last: usize) -> Result<Interval, String> {
    let end = |i| u64::try_from(i).map(|k| End::Closed { value: Q::from_u64(k) })
        .map_err(|_| "interval coordinate overflow".to_owned());
    Ok(Interval { low: end(first)?, high: end(last)? })
}

fn strips(payments: &[Q]) -> Result<Vec<Strip>, String> {
    let mut runs = Vec::new();
    let mut start = 0;
    while start < payments.len() {
        let mut end = start + 1;
        while end < payments.len() && payments[end] == payments[start] {
            end += 1;
        }
        if !payments[start].is_zero() {
            runs.push(Strip { interval: band(start, end - 1)?, payout: payments[start].clone() });
        }
        start = end;
    }
    Ok(runs)
}

struct Ladder<'a> {
    book: &'a LiveBook,
    side: Side,
    levels: Vec<(u64, Q)>,
}

fn candidate(
    menu: &Menu,
    group: Group,
    members: &[(&LiveBook, usize)],
    memo: &Memo,
) -> Result<Vec<Alternative>, String> {
    // Project the coupled scope's worlds strictly onto `members`'s own coordinates and deduplicate.
    // Unrelated claims in `menu.domain` cannot change any `member`'s payout, so
    // `min_{w in ordinary} sum_l (cash_l + pay_l(w)) x_l` is algebraically identical to the
    // quotient over distinct `(w.resolutions[j])_{j in members}` tuples (Meta-Law #1), avoiding
    // Cartesian LP blowups and fragmented strips on multi-factor scopes.
    let mut ordinary_set = BTreeSet::<Vec<&Resolution>>::new();
    let mut exceptional_set = BTreeSet::<Vec<&Resolution>>::new();
    let mut refund_bound = false;
    for w in &menu.domain.worlds {
        let projected: Vec<&Resolution> = members.iter().map(|(_, j)| &w.resolutions[*j]).collect();
        if members
            .iter()
            .all(|(_, j)| w.basis_tags[*j] == RuleBasisTag::Nominal)
        {
            ordinary_set.insert(projected);
        } else {
            // One all-refund completion bounds any nonnegative order vector
            // by zero at nonnegative fees. The zero vector attains that bound
            // in every completion. Validate the other awards too; only the LP
            // drops redundant inequalities, never the domain valued by the desk.
            if !refund_bound && projected.iter().all(|r| **r == Resolution::VoidRefund) {
                refund_bound = true;
            }
            exceptional_set.insert(projected);
        }
    }
    if ordinary_set.is_empty() {
        return Err("no ordinary common fixing assignment".into());
    }
    let ordinary: Vec<Vec<&Resolution>> = ordinary_set.into_iter().collect();
    let exceptional: Vec<Vec<&Resolution>> = exceptional_set.into_iter().collect();
    let mut payouts = Vec::new();
    let mut legs = Vec::new();
    let mut lots = Lots::new();
    let mut ladders = Vec::new();
    let mut limits = Vec::new();
    let mut resources = BTreeMap::new();
    let mut routes = BTreeMap::new();
    for (member_idx, &(book, _)) in members.iter().enumerate() {
        let settlement = book.settlement.as_ref().ok_or("unbound interval settlement")?;
        let funding = book.venue.terms().award_funding()?;
        for (side, levels, cache) in [
            (Side::Buy, &book.asks, &book.buy_routes),
            (Side::Sell, &book.bids, &book.sell_routes),
        ] {
            if !book.admits(side) || levels.is_empty() {
                continue;
            }
            let native = cache.get_or_init(|| RouteLadder::build(book, side, levels, &menu.inventory));
            let mut ladder = Ladder { book, side, levels: vec![] };
            let mut payments = BTreeMap::new();
            for proj in ordinary.iter().chain(&exceptional) {
                let r = proj[member_idx];
                if !payments.contains_key(r) {
                    match r {
                        Resolution::Determined(q) => {
                            payments.insert(r.clone(), settlement.pay(side, &Q::one(), q)?);
                        }
                        Resolution::VoidRefund => {}
                        Resolution::Pending => return Err("unresolved interval award".into()),
                    }
                }
            }
            let payments = Arc::new(payments);
            for (level, &(route_id, _)) in levels.iter().zip(native.0.iter()) {
                let route = menu.inventory.route_capacity(route_id).ok_or("unbound cover route")?;
                let resource = menu.inventory.resource_capacity(route.resource_id).ok_or("unbound cover resource")?;
                resources.insert(resource.id, resource);
                routes.insert(route_id, route);
                let id = u64::try_from(legs.len()).map_err(|_| "cover leg overflow")?;
                let Opt::Some { value: cost } = funding.outlay(side, &level.price) else {
                    return Err("unavailable interval principal".into());
                };
                let awards = ordinary
                    .iter()
                    .map(|proj| {
                        payments
                            .get(proj[member_idx])
                            .ok_or("noncash ordinary award")
                            .cloned()
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let fee = fee_floor(book, &level.price)?;
                refund_bound &= !fee.is_negative();
                legs.push(interval_cover::Leg {
                    id, route_id, strips: strips(&awards)?,
                    cash: cost.add(&fee).neg(),
                });
                payouts.push((id, member_idx, cost, payments.clone()));
                limits.push(Limit { terms: vec![(id, Q::one())], bound: level.qty.clone() });
                lots.insert(id, book.lot.to_q());
                ladder.levels.push((id, level.price.clone()));
            }
            ladders.push(ladder);
        }
    }
    if legs.is_empty() {
        return Ok(Vec::new());
    }
    let detailed = || {
        exceptional
            .iter()
            .map(|proj| {
                payouts
                    .iter()
                    .map(|(id, member_idx, cost, payments)| {
                        let payment = match proj[*member_idx] {
                            Resolution::VoidRefund => cost,
                            value @ Resolution::Determined(_) => {
                                payments.get(value).ok_or("unknown interval payment")?
                            }
                            Resolution::Pending => return Err("unresolved interval award"),
                        };
                        Ok((*id, payment.clone()))
                    })
                    .collect()
            })
            .collect::<Result<Vec<Vec<_>>, _>>()
    };
    let exceptions = if refund_bound {
        vec![payouts.iter().map(|(id, _, cost, _)| (*id, cost.clone())).collect()]
    } else {
        detailed()?
    };
    // Another route may consume the same source. Bring its reservation
    // into this local inventory even if it is not a proposed level.
    let mut reserved = Vec::new();
    for used in menu.reserved_uses.iter() {
        let route = menu.inventory.route_capacity(used.route_id).ok_or("unbound reserved route")?;
        if resources.contains_key(&route.resource_id) {
            routes.insert(route.id, route);
            reserved.push(used.clone());
        }
    }
    let program = Problem {
        domain: (0..ordinary.len()).map(|i| band(i, i)).collect::<Result<_, _>>()?,
        legs, resources: resources.into_values().collect(), routes: routes.into_values().collect(),
        limits, reserved, exceptions,
    };
    let (proof, reused) = memo.solve(group, program, lots)?;
    if refund_bound && (!proof.full.upper.is_zero() || !proof.full.lower.is_zero()
        || proof.full.quantities.values().any(|q| !q.is_zero()))
    {
        return Err("all-refund bound does not establish the zero witness".into());
    }
    #[cfg(test)]
    if refund_bound {
        let mut cold = proof.program.clone();
        cold.exceptions = detailed()?;
        let full = interval_cover::solve_grid(&cold, &proof.lots).unwrap();
        interval_cover::verify_grid(&cold, &proof.lots, &full).unwrap();
        assert!(full.lower == proof.full.lower && full.upper == proof.full.upper
            && full.quantities == proof.full.quantities);
    }
    let chosen = match &proof.conditional {
        Some(ordinary) => ordinary,
        None => &proof.full,
    };
    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
        eprintln!(
            "interval_cover books={} levels={} cells={} domain_worlds={} exceptions={} constraints={} reused={reused} full_positive={} conditional_positive={}",
            members.len(),
            proof.program.legs.len(),
            ordinary.len(),
            menu.domain.worlds.len(),
            exceptional.len(),
            proof.program.exceptions.len(),
            proof.full.lower.is_positive(),
            proof.conditional.is_some() && chosen.lower.is_positive(),
        );
    }
    if !chosen.lower.is_positive() {
        return Ok(Vec::new());
    }
    let mut orders = Vec::new();
    let mut grids = Vec::new();
    let mut uses = Vec::new();
    for ladder in ladders {
        let mut quantity = Q::zero();
        let mut limit = None;
        let mut planned = Vec::new();
        for (id, price) in ladder.levels {
            let q = &chosen.quantities[&id];
            if q.is_positive() {
                quantity = quantity.add(q);
                limit = Some(price);
                let index = usize::try_from(id).map_err(|_| "cover leg index")?;
                planned.push(RouteUse { route_id: proof.program.legs[index].route_id, quantity: q.clone() });
            }
        }
        let Some(price) = limit else { continue };
        let (leg, lot, depth) = bind_leg(
            ladder.book, ladder.side, LimitMode::IOC, price, quantity.clone(), false, &menu.inventory,
        )?;
        if !depth.iter().flat_map(|d| d.prefix(&quantity).map(|(_, u)| u)).eq(planned) {
            return Err("interval optimum does not bind an executable native prefix".into());
        }
        orders.push(leg);
        grids.push(lot);
        uses.extend(depth);
    }
    Alternative::with_sequential_variants(ActKind::CoupledBasket, orders, grids, uses)
}

pub(super) fn offer(
    menu: &mut Menu, markets: &[Arc<LiveBook>], members: &[usize], refused: &mut BTreeMap<String, u64>,
) {
    if menu.domain.observed_with.iter().all(Option::is_none) {
        return;
    }
    let mut groups = BTreeMap::<Group, Vec<_>>::new();
    let mut roster = Vec::new();
    for &i in members {
        let book = &*markets[i];
        let Some(settlement) = book.settlement.as_ref().filter(|_| book.immediate) else { continue };
        roster.push((book.origin.clone(), book.key.clone(), book.account.clone(), book.admits_buy, book.admits_sell));
        let Some(j) = menu.domain.claim_index(&book.origin, &book.key) else {
            *refused.entry("cover: foreign claim".into()).or_default() += 1;
            return;
        };
        if let Some(factor) = menu.domain.observed_with[j] {
            groups.entry((factor, scoped_key(settlement.asset.id()))).or_default().push((book, j));
        }
    }
    let memo = menu.domain.basket(roster);
    for (group, books) in groups {
        match candidate(menu, group, &books, &memo.cover) {
            Ok(alts) => {
                let mut added = false;
                for alt in alts {
                    let duplicate = menu.alternatives.iter().any(|prior| prior.id() == alt.id());
                    if std::env::var_os("SEMARB_DESK_PROFILE").is_some() {
                        eprintln!("interval_menu cut={} alternative={:?} sequential={} duplicate={duplicate}",
                            menu.cut, alt.id(), alt.sequential);
                    }
                    if !duplicate {
                        menu.alternatives.push(alt);
                        added = true;
                    }
                }
                if added {
                    menu.id = compute_menu_id(menu.cut, &menu.chain, &menu.numeraire, &menu.alternatives);
                }
            }
            Err(reason) => *refused.entry(format!("cover: {reason}")).or_default() += 1,
        }
    }
}

#[cfg(test)]
mod basket_tests {
    use super::*;
    use crate::outcome::{
        credal::CredalSet,
        joint::{assemble, decide},
        tests::{decision::one_take, eth_market},
    };
    use exact::schema::BookExtent;
    use view::liquidity::LiquidityInventory;

    #[test]
    fn recorded_offer_reaches_joint_comparison_with_refund_and_reservation() {
        let (mut scoped, funds, leg) = one_take(10);
        let (fold, agreement, venue, settlement, lot, ask, bid) = eth_market();
        let mut folded = fold.folded().clone();
        let records: Vec<serde_json::Value> = serde_json::from_str(include_str!("../eth_leg.json")).unwrap();
        let body: serde_json::Value = serde_json::from_str(records[0]["body"].as_str().unwrap()).unwrap();
        let size = |name: &str| intake::forecast::number(body["markets"][0][name].as_str().unwrap()).unwrap();
        let asks = [BookLevel { price: ask, qty: size("yes_ask_size_fp") }];
        let bids = [BookLevel { price: bid, qty: size("yes_bid_size_fp") }];
        let menu = &mut scoped.menus[0];
        folded.market.snapshot("kalshi", 1, &agreement, BookExtent::Full, &bids, &asks,
            None, view::OriginState { epoch: 0, in_maintenance: false },
            false, None, 1, menu.at, None);
        menu.inventory = Arc::new(LiquidityInventory::at(&folded, &menu.now).into());
        // Controlled common-fixing question on a recorded claim. The
        // ordinary completion pays; the independent void still refunds.
        let rows = ScopeFactor::Rows {
            claims: vec![0], rows: vec![vec![Some(Resolution::Determined(Q::one()))], vec![None]],
            observation: true,
        };
        menu.domain = Arc::new(WorldDomain::compile(menu.domain.claims.clone(), &[rows], &[]).unwrap());
        assert!(menu.domain.worlds.len() > 2);
        menu.alternatives.truncate(1);
        let book = Arc::new(LiveBook {
            account: funds.pools[0].account.clone(), origin: leg.origin.clone(),
            listing: Arc::new(fold.view().listing(&agreement).unwrap()),
            key: leg.listing.clone(), agreement, bids: Arc::from(bids), asks: Arc::from(asks.clone()),
            venue, settlement: Some(settlement), lot, tick: PosQ::one(), units: Q::one(),
            admits_buy: true, admits_sell: false, quotes: vec![], immediate: true, resting: false,
            plans: Arc::default(), compiled_scope: Default::default(),
            buy_routes: Default::default(), sell_routes: Default::default(),
        });
        let mut refused = BTreeMap::new();
        let markets = std::slice::from_ref(&book);
        offer(menu, markets, &[0], &mut refused);
        assert!(refused.is_empty(), "{refused:?}");
        assert_eq!(menu.alternatives.len(), 2);
        let id = menu.alternatives[1].id();
        offer(menu, markets, &[0], &mut refused);
        assert_eq!(menu.alternatives.len(), 2);
        assert_eq!(menu.alternatives[1].id(), id);
        let joint = assemble(&scoped, &funds, &CredalSet::vacuous(), &BTreeMap::new()).unwrap();
        assert!(joint.columns.iter().any(|col| col.kind == ActKind::CoupledBasket));
        decide(&joint).unwrap();
        let menu = &mut scoped.menus[0];
        let route_id = menu.alternatives[1].route_uses[0].0[0].0;
        menu.alternatives.truncate(1);
        menu.reserved_uses = Arc::new(vec![RouteUse { route_id, quantity: asks[0].qty.clone() }]);
        offer(menu, markets, &[0], &mut refused);
        assert!(refused.is_empty(), "{refused:?}");
        assert_eq!(menu.alternatives.len(), 1);
    }

    #[test]
    fn multi_factor_domain_projects_to_minimal_member_cells_with_exact_parity() {
        let (mut scoped, funds, leg) = one_take(10);
        let (fold, agreement, venue, settlement, lot, ask, bid) = eth_market();
        let mut folded = fold.folded().clone();
        let records: Vec<serde_json::Value> =
            serde_json::from_str(include_str!("../eth_leg.json")).unwrap();
        let body: serde_json::Value =
            serde_json::from_str(records[0]["body"].as_str().unwrap()).unwrap();
        let size = |name: &str| {
            intake::forecast::number(body["markets"][0][name].as_str().unwrap()).unwrap()
        };
        let asks = [BookLevel {
            price: ask,
            qty: size("yes_ask_size_fp"),
        }];
        let bids = [BookLevel {
            price: bid,
            qty: size("yes_bid_size_fp"),
        }];
        let menu = &mut scoped.menus[0];
        folded.market.snapshot(
            "kalshi",
            1,
            &agreement,
            BookExtent::Full,
            &bids,
            &asks,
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
        menu.inventory = Arc::new(LiquidityInventory::at(&folded, &menu.now).into());
        let book = Arc::new(LiveBook {
            account: funds.pools[0].account.clone(),
            origin: leg.origin.clone(),
            listing: Arc::new(fold.view().listing(&agreement).unwrap()),
            key: leg.listing.clone(),
            agreement,
            bids: Arc::from(bids),
            asks: Arc::from(asks),
            venue,
            settlement: Some(settlement.clone()),
            lot,
            tick: PosQ::one(),
            units: Q::one(),
            admits_buy: true,
            admits_sell: false,
            quotes: vec![],
            immediate: true,
            resting: false,
            plans: Arc::default(),
            compiled_scope: Default::default(),
            buy_routes: Default::default(),
            sell_routes: Default::default(),
        });
        let markets = std::slice::from_ref(&book);

        // Baseline single-claim domain with 1 ordinary outcome + 1 void exception.
        let base_claim = menu.domain.claims[0].clone();
        let base_factor = ScopeFactor::Rows {
            claims: vec![0],
            rows: vec![vec![Some(Resolution::Determined(Q::one()))], vec![None]],
            observation: true,
        };
        menu.domain = Arc::new(
            WorldDomain::compile(
                vec![base_claim.clone()],
                std::slice::from_ref(&base_factor),
                &[],
            )
            .unwrap(),
        );
        menu.alternatives.truncate(1);
        let mut refused_base = BTreeMap::new();
        offer(menu, markets, &[0], &mut refused_base);
        assert!(refused_base.is_empty(), "{refused_base:?}");
        assert_eq!(menu.alternatives.len(), 2);
        let expected_id = menu.alternatives[1].id();

        // Inflate the same domain with 6 unrelated binary claims in a second independent factor
        // (multiplying `menu.domain.worlds` by 3^6 / 2^6 >> 64 while claim 0's own projection stays
        // exactly 1 ordinary + 1 exceptional cell).
        let mut claims = vec![base_claim];
        for idx in 1..=6usize {
            let mut extra = claims[0].clone();
            extra.listing = (
                b"kalshi market".to_vec(),
                format!("KXOTHER-{idx}").into_bytes(),
            );
            claims.push(extra);
        }
        let mut extra_factors = vec![base_factor];
        for idx in 1..=6usize {
            extra_factors.push(ScopeFactor::Rows {
                claims: vec![idx],
                rows: vec![
                    vec![Some(Resolution::Determined(Q::zero()))],
                    vec![Some(Resolution::Determined(Q::one()))],
                ],
                observation: false,
            });
        }
        menu.domain = Arc::new(WorldDomain::compile(claims, &extra_factors, &[]).unwrap());
        assert!(
            menu.domain.worlds.len() >= 128,
            "domain must be inflated by unrelated factors (got {})",
            menu.domain.worlds.len()
        );
        menu.alternatives.truncate(1);
        let mut refused_inflated = BTreeMap::new();
        offer(menu, markets, &[0], &mut refused_inflated);
        assert!(refused_inflated.is_empty(), "{refused_inflated:?}");
        assert_eq!(menu.alternatives.len(), 2);
        assert_eq!(menu.alternatives[1].id(), expected_id);

        // Positive witness: inspect the memoized Problem directly and assert `domain.len() == 1`
        // (collapsed from >= 128 raw domain worlds!) and `exceptions.len() == 1`.
        let roster = vec![(
            book.origin.clone(),
            book.key.clone(),
            book.account.clone(),
            book.admits_buy,
            book.admits_sell,
        )];
        let memo = menu.domain.basket(roster);
        let cached = memo
            .cover
            .0
            .lock()
            .unwrap()
            .get(&(0usize, scoped_key(settlement.asset.id())))
            .cloned()
            .expect("cached projected interval_cover problem");
        assert_eq!(
            cached.program.domain.len(),
            1,
            "unrelated factors must collapse to 1 projected ordinary cell"
        );
        assert_eq!(cached.program.exceptions.len(), 1);
    }
}
