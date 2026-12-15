use super::*;
use crate::outcome::{
    menu::{working_leg, Working},
    world::WorkingOrder,
};
use proposer::factored::hold_point;
use reading::outcome::Compiler;
use view::{Event, OrderIntent};

#[test]
fn only_a_released_reserve_funds_new_orders() {
    let (mut scoped, mut bankroll, mut take) = one_take(200);
    // Under the recorded terms, 200 hundredths at $0.48 reserve $1.02 at the least-fill bound.
    // The standing bid for 45 at $0.18 reserves $9.0195. The account has $10.0395 in all.
    take.limit = q(48, 100);
    let mut bid = take.with_quantity(Q::from_u64(45)).unwrap();
    bid.mode = LimitMode::GTC;
    bid.limit = q(18, 100);
    let free = q(102, 100);
    let held = q(90_195, 10_000);
    bankroll.pools[0].available_cash = free.clone();
    bankroll.working_orders.push(WorkingOrder {
        origin: bid.origin.clone(),
        account: bankroll.pools[0].account.clone(),
        client_order_id: "standing".into(),
        listing: Agreement::of(exact::name::Scoped::of(&bid.listing.0, &bid.listing.1)),
        intent: OrderIntent::BuyLong,
        limit: bid.limit.clone(),
        remaining_qty: bid.quantity.clone(),
    });
    let menu = &scoped.menus[0];
    let lots = menu.alternatives[1].lots.clone();
    let entry =
        |leg: Leg| Alternative::orders(ActKind::Take, vec![leg], lots.clone(), Vec::new()).unwrap();
    let mut second = take.with_quantity(Q::from_u64(14)).unwrap();
    second.limit = q(58, 100);
    let mut reads = edge(&take);
    reads.laws.extend(edge(&second).laws);
    scoped.menus[0] = Menu::build(
        menu.cut,
        menu.at,
        menu.now.clone(),
        menu.chain,
        menu.numeraire.clone(),
        menu.domain.clone(),
        menu.inventory.clone(),
        menu.reserved_uses.clone(),
        vec![Alternative::hold(), entry(take), entry(second)],
        Vec::new(),
        vec![Working { order: 0, leg: bid }],
    )
    .unwrap();

    let before = assemble(&scoped, &bankroll, &reads, &BTreeMap::new()).unwrap();
    let small = before.columns[0].units.clone();
    let large = before.columns[1].units.clone();
    assert!(before.reserved[0][0].mul(&small) == free);
    assert!(before.reserved[1][0].mul(&large) == q(854, 100));
    assert!(before.reserved[2][0] == held);
    assert!(
        before
            .problem
            .domain
            .free_wealth
            .mul(&before.bankroll.to_q())
            == free.add(&held)
    );
    let row = before.pool_rows[0].unwrap();
    assert!(before.problem.portfolio_b[row] == free);
    for keep in [Q::zero(), Q::one()] {
        let feasible = |a: Q, b: Q| hold_point(&before.problem, &[a, b, keep.clone()]).is_ok();
        assert!(feasible(Q::zero(), Q::zero()));
        assert!(feasible(small.clone(), Q::zero()));
        assert!(!feasible(Q::zero(), large.clone()));
        assert!(!feasible(small.clone(), Q::one()));
    }

    // A later cut confirms cancellation without a fill and restores the $9.0195.
    scoped.menus[0].working.clear();
    bankroll.working_orders.clear();
    bankroll.pools[0].available_cash = free.add(&held);
    let after = assemble(&scoped, &bankroll, &reads, &BTreeMap::new()).unwrap();
    assert!(hold_point(&after.problem, &[small.clone(), large.clone()]).is_ok());
    bankroll.pools[0].maintenance_floor = Q::one();
    let floor = assemble(&scoped, &bankroll, &reads, &BTreeMap::new()).unwrap();
    assert!(hold_point(&floor.problem, &[Q::zero(), large.clone()]).is_ok());
    assert!(hold_point(&floor.problem, &[small, large]).is_err());
}

#[test]
fn working_quantity_counts_each_execution_once_as_fills_and_statuses_overtake_each_other() {
    let (mut f, listing, _, settlement, _, _, bid) = eth_market();
    let status = |filled| Event::OrderState {
        origin: "kalshi".into(),
        account: "control".into(),
        asset: settlement.asset.clone(),
        listing: listing.clone(),
        order_id: "sale".into(),
        client_order_id: "standing".into(),
        side: Side::Sell,
        intent: OrderIntent::SellLong,
        limit: bid.clone(),
        qty: Q::from_u64(10),
        filled: Some(Q::from_u64(filled)),
        terminal: false,
        status: "resting".into(),
    };
    let fill = |order: &str, trade: &str, qty| Event::Fill {
        origin: "kalshi".into(),
        account: "control".into(),
        asset: settlement.asset.clone(),
        listing: listing.clone(),
        order_id: order.into(),
        trade_id: trade.into(),
        side: Side::Sell,
        intent: OrderIntent::SellLong,
        price: bid.clone(),
        qty: Q::from_u64(qty),
        fee: Q::zero(),
    };
    let mut compiler = Compiler::default();
    for (event, remaining) in [
        (status(0), 10),
        (fill("sale", "a", 2), 8),
        (fill("sale", "a", 2), 8),
        (fill("other", "b", 5), 8),
        (status(2), 8),
        (status(5), 5),
        (fill("sale", "c", 4), 4),
        (fill("sale", "d", 4), 0),
    ] {
        let cut = f.view().cut_u64() + 1;
        let stamp = f.view().last_stamp().unwrap();
        f.folded_mut().apply(cut, stamp, &event);
        let ledger = f
            .view()
            .account("kalshi", "control", &settlement.asset)
            .unwrap();
        let working = WorkingOrder::from_ledger(ledger, "standing");
        if remaining == 0 {
            assert!(working.is_none());
            continue;
        }
        let (leg, _) = working_leg(f.view(), &mut compiler, &working.unwrap()).unwrap();
        assert!(leg.quantity == Q::from_u64(remaining));
        assert!(leg.side == Side::Sell && leg.closing);
        assert!(leg.reserve().unwrap().is_empty());
    }
}

#[test]
fn only_sales_of_claims_close_positions() {
    let (market, listing, _, _, _, _, bid) = eth_market();
    let mut working = WorkingOrder {
        origin: "kalshi".into(),
        account: "control".into(),
        client_order_id: "standing".into(),
        listing,
        intent: OrderIntent::BuyLong,
        limit: bid,
        remaining_qty: Q::one(),
    };
    let mut compiler = Compiler::default();
    for (intent, side, closing) in [
        (OrderIntent::BuyLong, Side::Buy, false),
        (OrderIntent::SellLong, Side::Sell, true),
        (OrderIntent::BuyShort, Side::Sell, false),
        (OrderIntent::SellShort, Side::Buy, true),
    ] {
        working.intent = intent;
        let (leg, _) = working_leg(market.view(), &mut compiler, &working).unwrap();
        assert!(leg.side == side && leg.closing == closing);
        assert!(leg.reserve().unwrap().is_empty() == closing);
    }
    let (spot, _) = coinbase_book();
    working.origin = "coinbase".into();
    working.listing = spot
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    working.intent = OrderIntent::SellLong;
    let (sale, _) = working_leg(spot.view(), &mut compiler, &working).unwrap();
    assert!(sale.side == Side::Sell && !sale.closing);
}
