use super::*;
use crate::outcome::{joint::orders, world::HeldClaim};
use exact::schema::BookExtent;
use proposer::factored::hold_point;
use reading::{outcome::Compiler, semantic::egraph::LoweredJointRelation};

/// Replay the recorded top through the same market fold, menu, route inventory and
/// lot restrictions as the running desk. The probability reads below are controls.
pub(in crate::outcome) fn book() -> (intake::Fold, Scoped, BankrollState, Leg) {
    let (mut f, listing, _, _, _, ask, bid) = eth_market();
    let (_, bankroll, _) = one_take(1);
    let rows: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("../../eth_leg.json")).unwrap();
    let data: serde_json::Value = serde_json::from_str(rows[0]["body"].as_str().unwrap()).unwrap();
    let qty = |name: &str| number(data["markets"][0][name].as_str().unwrap()).unwrap();
    let size = qty("yes_ask_size_fp");
    let cut = f.view().cut_u64();
    let mut stamp = f.view().last_stamp().unwrap();
    stamp.monotonic_ns += 1;
    stamp.wall_ns = 1_797_045_600_000_000_000;
    f.folded_mut().apply(
        cut,
        stamp,
        &view::Event::BookSnapshot {
            origin: "kalshi".into(),
            stream_id: 1,
            listing,
            extent: BookExtent::Full,
            bids: vec![level(&bid, &qty("yes_bid_size_fp"))],
            asks: vec![level(&ask, &size)],
            sequence: Some(1),
        },
    );
    let lowered = LoweredJointRelation {
        coordinate_classes: BTreeMap::new(),
        claims: vec![],
        factors: vec![],
        credal_factors: vec![],
        walls: vec![],
        credal_walls: vec![],
        normative_programs: vec![],
        unlowered: vec![],
    };
    let scoped = Scoped::from_view(
        f.folded(),
        &mut Compiler::default(),
        &lowered,
        [0; 32],
        &bankroll,
        &BTreeMap::new(),
    )
    .unwrap();
    let take = scoped
        .menus
        .iter()
        .flat_map(|menu| &menu.alternatives)
        .find(|a| a.kind == ActKind::Take && a.legs[0].side == Side::Buy && a.legs[0].limit == ask)
        .expect("the recorded ask is executable");
    assert!(take.legs[0].quantity == size && size == Q::from_u64(1099));
    assert!(take.route_uses.len() == 1 && take.route_uses[0].quantity == size);
    let leg = take.legs[0].clone();
    (f, scoped, bankroll, leg)
}

#[test]
fn deeper_display_sends_only_the_supported_order_through_the_recorded_route() {
    let (f, mut scoped, bankroll, leg) = book();
    let read = leg.with_quantity(Q::from_u64(10)).unwrap();
    let joint = assemble(&scoped, &bankroll, &edge(&read), &BTreeMap::new()).unwrap();
    assert_eq!(joint.columns.len(), 1);
    let decision = decide(&joint).unwrap();
    let (send, cancel) = orders(&joint, &decision).unwrap();
    assert_eq!(decision.tier, Some(Tier::CredalGrowth));
    assert_eq!(send.len(), 1);
    assert!(cancel.is_empty() && OrderRef::of(&send[0].2) == OrderRef::of(&read));
    let col = &joint.columns[0];
    assert!(hold_point(&joint.problem, &[col.units.add(&Q::one())]).is_err());
    let native = check_wire(&f, &send[0].2, joint.reserved[0][0].mul(&decision.units[0]));
    let menu = &mut scoped.menus[0];
    let route = menu.inventory.route(&native).unwrap().id;
    menu.reserved_uses = Arc::new(vec![exact::liquidity::RouteUse {
        route_id: route,
        quantity: leg.quantity.sub(&Q::from_u64(9)),
    }]);
    let thinner = assemble(&scoped, &bankroll, &edge(&read), &BTreeMap::new()).unwrap();
    assert!(hold_point(&thinner.problem, &decision.units).is_err());
    let fewer = decide(&thinner).unwrap();
    let (smaller, _) = orders(&thinner, &fewer).unwrap();
    assert_eq!(smaller.len(), 1);
    assert!(smaller[0].2.quantity == Q::from_u64(9));
    // A different limit is a different arrival event.
    let mut away = read;
    away.limit = away.limit.add(&q(1, 100));
    let none = assemble(&scoped, &bankroll, &edge(&away), &BTreeMap::new()).unwrap();
    assert!(none.columns.is_empty());
}

#[test]
fn stronger_small_size_cannot_finance_a_larger_take_or_a_second_copy() {
    let (scoped, mut bankroll, large) = one_take(1_000);
    let small = large.with_quantity(Q::one()).unwrap();
    let mut reads = edge(&small);
    reads.laws.push(Law::Event {
        parts: vec![Part {
            order: OrderRef::of(&large),
            filled: Some(true),
            paid: None,
        }],
        lower: q(1, 100),
        upper: Q::one(),
    });
    let joint = assemble(&scoped, &bankroll, &reads, &BTreeMap::new()).unwrap();
    assert_eq!(joint.columns.len(), 2);
    let together: Vec<_> = joint.columns.iter().map(|c| c.units.clone()).collect();
    assert!(hold_point(&joint.problem, &together).is_err());
    let decision = decide(&joint).unwrap();
    let (send, _) = orders(&joint, &decision).unwrap();
    assert_eq!(send.len(), 1);
    assert!(send[0].2.quantity == small.quantity);

    // Half a contract is affordable. The one-contract evidence still speaks to it.
    let mut other = bankroll.pools[0].clone();
    other.origin = "other".into();
    bankroll.pools.push(other);
    bankroll.pools[0].available_cash = q(20, 100);
    let limited = assemble(&scoped, &bankroll, &reads, &BTreeMap::new()).unwrap();
    let (send, _) = orders(&limited, &decide(&limited).unwrap()).unwrap();
    assert_eq!(send.len(), 1);
    assert!(send[0].2.quantity == q(1, 2));
}

#[test]
fn a_closing_position_cannot_be_sold_again_at_another_limit() {
    let (mut scoped, mut bankroll, leg) = one_take(100);
    let menu = &mut scoped.menus[0];
    let lots = menu.alternatives[1].lots.clone();
    let position = HeldClaim {
        origin: leg.origin.clone(),
        account: bankroll.pools[0].account.clone(),
        holding: Holding {
            listing: leg.listing.clone(),
            side: leg.side,
            quantity: leg.quantity.clone(),
        },
        principal_basis: leg.limit.clone(),
        venue: leg.venue().unwrap().clone(),
        settlement: leg.settlement().unwrap().clone(),
    };
    let mut other = position.clone();
    other.account = "elsewhere".into();
    bankroll.holdings.push(other);
    bankroll.holdings.push(position);
    menu.holdings.extend([0, 1]);
    menu.alternatives.truncate(1);
    let mut evidence = CredalSet::vacuous();
    for price in [q(36, 100), q(35, 100)] {
        let mut exit = leg
            .close_leg(&leg.quantity, &price, LimitMode::IOC)
            .unwrap();
        exit.account = Some(bankroll.pools[0].account.clone());
        evidence.laws.extend(edge(&exit).laws);
        menu.alternatives.push(
            Alternative::orders(ActKind::UnwindPosition, vec![exit], lots.clone(), vec![]).unwrap(),
        );
    }
    let joint = assemble(&scoped, &bankroll, &evidence, &BTreeMap::new()).unwrap();
    assert!(hold_point(&joint.problem, &[q(50, 1), q(50, 1)]).is_ok());
    assert!(hold_point(&joint.problem, &[q(50, 1), q(51, 1)]).is_err());
}

pub(in crate::outcome) fn check_wire(
    f: &intake::Fold,
    order: &Leg,
    reserved: Q,
) -> view::liquidity::NativeRouteKey {
    // Reprice the actual wire independently, then compare the custodian's reservation
    // with the level consumed by the desk.
    use intake::order_wire::{
        recompute_wire_order_bounds_at, write_order_body_bytes, OutboundOrderIntent, TimeInForce,
    };
    let now = f.view().current_utc().unwrap();
    let intent = OutboundOrderIntent {
        origin: order.origin.clone(),
        account: "control".into(),
        client_order_id: "eth-check".into(),
        listing_code: String::from_utf8(order.listing.1.clone()).unwrap(),
        intent: order.intent().unwrap(),
        qty: order.quantity.clone(),
        limit_price: order.limit.clone(),
        worst_debit: reserved.clone(),
        worst_loss: reserved.clone(),
        time_in_force: TimeInForce::ImmediateOrCancel,
        post_only: false,
        deadline_monotonic_ns: 1,
    };
    let mut bytes = Vec::new();
    let meta = write_order_body_bytes(f.view(), &intent, &now, &mut bytes).unwrap();
    let body: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        body["side"],
        if order.side == Side::Buy {
            "bid"
        } else {
            "ask"
        }
    );
    let (debit, loss) = recompute_wire_order_bounds_at(
        Some(f.folded()),
        &intent.origin,
        &intent.account,
        &meta.method,
        &meta.target,
        Some(&body),
        &now,
    )
    .unwrap();
    // Ten YES at 37c or ten NO at 64c, including the recorded fee and balance grids.
    let expected = match order.side {
        Side::Buy => q(39_642, 10_000),
        Side::Sell => q(66_623, 10_000),
    };
    let postings = order.reserve().unwrap();
    assert!(postings.len() == 1 && postings[0].amount.neg() == debit);
    assert!(debit == expected && loss == expected && debit.compare(&reserved) != Cmp::Greater);
    let checked =
        intake::liquidity::admit_wire_liquidity(f.folded(), &order.origin, &body, &now).unwrap();
    let [use_] = checked.reservation.uses.as_slice() else {
        panic!("one recorded level")
    };
    assert!(
        use_.quantity == order.quantity
            && use_.native.side == order.side
            && use_.native.price == order.limit
    );

    use_.native.clone()
}

#[test]
fn opening_no_consumes_the_recorded_yes_bid_on_the_custody_wire() {
    let (f, scoped, bankroll, _) = book();
    let no = scoped
        .menus
        .iter()
        .flat_map(|menu| &menu.alternatives)
        .find(|a| a.kind == ActKind::Take && a.legs[0].side == Side::Sell)
        .unwrap();
    let read = no.legs[0].with_quantity(Q::from_u64(10)).unwrap();
    let joint = assemble(&scoped, &bankroll, &edge(&read), &BTreeMap::new()).unwrap();
    let decision = decide(&joint).unwrap();
    let (send, _) = orders(&joint, &decision).unwrap();
    assert_eq!(send.len(), 1);
    let native = check_wire(&f, &send[0].2, joint.reserved[0][0].mul(&decision.units[0]));
    assert!(native.side == Side::Sell && native.price == q(36, 100));
}

#[test]
fn a_shared_order_cannot_spend_the_same_fill_evidence_twice() {
    let (mut scoped, bankroll, leg) = one_take(100);
    let menu = &mut scoped.menus[0];
    let solo = &menu.alternatives[1];
    let mut other = leg.clone();
    other.side = Side::Sell;
    other.limit = q(36, 100);
    let basket = Alternative::orders(
        ActKind::CoupledBasket,
        vec![leg.clone(), other],
        vec![solo.lots[0].clone(), solo.lots[0].clone()],
        vec![],
    )
    .unwrap();
    menu.alternatives.push(basket);
    let joint = assemble(&scoped, &bankroll, &edge(&leg), &BTreeMap::new()).unwrap();
    assert_eq!(joint.columns.len(), 2);
    let a = joint.columns[0].units.clone();
    let b = joint.columns[1].units.clone();
    assert!(hold_point(&joint.problem, &[a, Q::zero()]).is_ok());
    assert!(hold_point(&joint.problem, &[Q::zero(), b.clone()]).is_ok());
    assert!(hold_point(&joint.problem, &[Q::one(), b]).is_err());
}
