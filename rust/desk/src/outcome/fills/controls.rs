//! Hold the recorded market and order fixed while varying one read.
//! Test both the retained fill rows and a full reconstruction.
use super::{
    tests::{timings, tracked},
    *,
};
use crate::outcome::{
    observation::checkpoint::Store,
    tests::{decision::one_take, eth_market},
};
use exact::schema::{BookExtent, BookLevel};
use intake::markets::Observed;

type Floors = Vec<(Option<bool>, Q)>;

fn rows(laws: &FillLaws) -> Floors {
    laws.iter()
        .map(|law| match law {
            Law::Event { lower, .. } => (None, lower.clone()),
            Law::ConditionalFill {
                positive, lower, ..
            } => (Some(*positive), lower.clone()),
            Law::World { .. }
            | Law::Rows { .. }
            | Law::Combination { .. }
            | Law::Contact { .. }
            | Law::Accrual(_) => panic!("unexpected IOC law"),
        })
        .collect()
}

fn price(
    fills: &Fills,
    view: &Folded,
    scoped: &Scoped,
    routes: &RoundTrips,
    index: &mut FillIndex,
) -> (Floors, BTreeMap<String, u64>) {
    let evaluate = |index: &mut FillIndex| {
        let (laws, refusals) = fills
            .price_orders(view, scoped, &BookIndex::at(view), index, routes, |_| true)
            .unwrap();
        (rows(&laws), refusals)
    };
    let warm = evaluate(index);
    let rebuilt = evaluate(&mut FillIndex::default());
    assert!(warm == rebuilt);
    warm
}

#[test]
fn cold_ioc_follows_size_timing_coverage_and_first_peer_across_attach() {
    let (mut scoped, _, leg) = one_take(10);
    scoped.menus[0].at.monotonic_ns = 13_303_485_448_681;
    let now = scoped.menus[0].at;
    let (_, listing, _, _, lot, ask, bid) = eth_market();
    let book = |qty: Q, extent| {
        let mut view = Folded::default();
        view.apply(
            1,
            now,
            &Event::BookSnapshot {
                origin: leg.origin.clone(),
                listing: listing.clone(),
                stream_id: 30,
                extent,
                bids: vec![BookLevel {
                    price: bid.clone(),
                    qty: leg.quantity.clone(),
                }],
                asks: vec![BookLevel {
                    price: ask.clone(),
                    qty,
                }],
                sequence: Some(1),
            },
        );
        view
    };
    let view = book(leg.quantity.clone(), BookExtent::Full);
    let fills = tracked(&view, &leg);
    let routes = timings();
    let all = routes.before(3);
    assert_eq!(all.measured("kalshi"), Some(32_434_000));
    assert_eq!(routes.before(2).measured("kalshi"), Some(33_798_000));
    let mut cache = FillIndex::default();
    let missing = "fill law: cold IOC missing latency or depletion rate";
    for (model, delays) in [(&fills, routes.before(0)), (&Fills::default(), all.clone())] {
        let (laws, refused) = price(model, &view, &scoped, &delays, &mut cache);
        assert!(laws.is_empty());
        assert_eq!(refused.get(missing), Some(&1));
    }
    let (first, refused) = price(&fills, &view, &scoped, &all, &mut cache);
    assert!(refused.is_empty());
    let [
        (None, lower),
        (Some(true), favorable),
        (Some(false), adverse),
    ] = first.as_slice()
    else {
        panic!("expected marginal and both conditional floors")
    };
    assert!(favorable.is_positive() && favorable.compare(lower) == Cmp::Less);
    assert!(adverse.compare(lower) == Cmp::Greater && adverse.compare(&Q::one()) == Cmp::Less);
    let (slower, _) = price(&fills, &view, &scoped, &routes.before(2), &mut cache);
    assert!(slower[0].1.compare(lower) == Cmp::Less);
    scoped.menus[0].at.monotonic_ns += 1_000_000;
    let (older, _) = price(&fills, &view, &scoped, &all, &mut cache);
    assert!(older[0].1.compare(lower) == Cmp::Less);
    scoped.menus[0].at = now;
    let thin = book(lot.to_q(), BookExtent::Full);
    let (empty, refused) = price(&fills, &thin, &scoped, &all, &mut cache);
    assert!(empty.is_empty());
    assert_eq!(
        refused.get("fill law: displayed depth below size"),
        Some(&1)
    );
    let top = book(leg.quantity.clone(), BookExtent::Top);
    assert!(price(&fills, &top, &scoped, &all, &mut cache).0 == first);
    let mut bytes = Vec::new();
    fills.save(&mut bytes).unwrap();
    let mut resumed = Fills::load(&mut bytes.as_slice()).unwrap();
    assert_eq!(resumed.digest(), fills.digest());
    assert!(price(&resumed, &view, &scoped, &all, &mut cache).0 == first);
    resumed.market_change(&Observed::Discontinuity {
        run: 1,
        from: 2,
        to: 3,
    });
    assert_eq!(
        price(&resumed, &view, &scoped, &all, &mut cache)
            .1
            .get(missing),
        Some(&1)
    );

    let kind = Kind {
        origin: leg.origin.clone(),
        buy: true,
        immediate: true,
        post_only: false,
        through: None,
        spread: None,
        quantity: format_ratio(&leg.quantity),
    };
    let sample = Count {
        first: 0,
        labels: 10,
        whole: 8,
        paid_labels: 0,
        paid_whole: 0,
        unpaid_labels: 0,
        unpaid_whole: 0,
    };
    resumed
        .replace_counts(Arc::new(BTreeMap::from([(kind, sample)])))
        .unwrap();
    let (peer, refused) = price(&resumed, &view, &scoped, &routes.before(0), &mut cache);
    assert!(refused.is_empty());
    let local = Trials::default();
    let expected = down(local.band(Trials::counts(10, 8).siblings(local, IOC)).0);
    assert!(peer[0].1 == expected);
    resumed.replace_counts(Arc::default()).unwrap();
    assert_eq!(
        price(&resumed, &view, &scoped, &all, &mut cache)
            .1
            .get(missing),
        Some(&1)
    );
    assert!(price(&fills, &view, &scoped, &all, &mut cache).0 == first);
}

#[test]
fn market_change_feed_and_tape_order_share_coverage_until_a_gap() {
    use crate::markout::tests::coinbase_book;
    use tape::shm::changes::{Made, Top};
    use view::{LevelOp, LevelUpdate, Op, Transition};
    let (mut fold, first) = coinbase_book();
    let listing = fold
        .view()
        .resolved_listing_by_code("coinbase", "BTC-USD")
        .unwrap()
        .agreement;
    let book = fold.folded().market.book("coinbase", &listing).unwrap();
    let (stream_id, epoch) = (book.stream_id, book.epoch);
    let ask = book.asks.first().unwrap();
    let bid = book.bids.first().unwrap();
    let depth = tape::shm::cells::CellRead {stream_id, epoch, ..Default::default()};
    let change = |step: &Transition| Observed::Book {
        depth: &depth,
        slot: 0,
        listing: Arc::new(listing.clone()),
        origin: "coinbase".into(),
        made: Made {
            receipt: step.cut,
            stream_id,
            monotonic_ns: step.stamp.monotonic_ns,
            wall_ns: step.stamp.wall_ns,
        },
        top: Top {
            epoch,
            held: true,
            ask: None,
            bid: None,
        },
    };
    let name = ("coinbase".to_owned(), scoped_key(listing.id()));
    let mut split = Fills::default();
    let mut full = Fills::default();
    full.transition_books(fold.folded(), &first);
    split.market_change(&change(&first));
    let before = BookIndex::at(fold.folded());
    assert_eq!(full.digest(), split.digest());
    assert_eq!(split.activity.span(&name, &before), None);
    let delta = Transition {
        cut: first.cut + 1,
        stamp: view::Stamp {
            monotonic_ns: first.stamp.monotonic_ns + 1_000_000_000,
            wall_ns: first.stamp.wall_ns + 1_000_000_000,
        },
        ops: vec![Op::Apply {
            event: Event::BookUpdates {
                origin: name.0.clone(),
                stream_id,
                listing: listing.clone(),
                sequence: Some(25),
                updates: vec![LevelUpdate {
                    side: Side::Sell,
                    price: ask.price,
                    qty: Q::zero(),
                    op: LevelOp::SetLevel,
                }],
            },
            sequenced: true,
            sending_wall_ns: None,
        }],
    };
    fold.folded_mut().apply_transition(&delta);
    let after = BookIndex::at(fold.folded());
    full.transition_books(fold.folded(), &delta);
    split.market_change(&change(&delta));
    split.market_change(&change(&delta));
    assert_eq!(split.activity.span(&name, &after), Some((1, 1_000_000_000)));
    assert_eq!(full.digest(), split.digest());
    assert!(
        after
            .touch(&fold.folded().market, &name)
            .unwrap()
            .0
            .as_ref()
            == Some(&bid.price)
    );
    split.market_change(&Observed::Discontinuity {
        run: 2,
        from: 4,
        to: 7,
    });
    assert_eq!(split.activity.span(&name, &after), None);
    split.market_change(&change(&delta));
    assert_eq!(split.activity.span(&name, &after), None);
    split.market_change(&Observed::Ended {
        origin: name.0.clone(),
        listing,
        made: Made {
            stream_id,
            receipt: delta.cut + 1,
            monotonic_ns: delta.stamp.monotonic_ns + 1,
            wall_ns: delta.stamp.wall_ns + 1,
        },
    });
    assert_eq!(split.activity.span(&name, &after), None);
}

#[test]
fn resting_without_prints_is_distinct_from_a_cold_take() {
    let (mut scoped, _, _) = one_take(10);
    scoped.menus[0].alternatives[1].legs[0].mode = intake::admission::LimitMode::GTC;
    let (laws, refused) = price(
        &Fills::default(),
        &Folded::default(),
        &scoped,
        &timings().before(3),
        &mut FillIndex::default(),
    );
    assert!(laws.is_empty());
    assert_eq!(
        refused.get("fill law: no contact evidence for resting order"),
        Some(&1)
    );
}

#[test]
fn only_selected_stream_coverage_survives_attach_and_shadow_retirement() {
    use tape::shm::changes::Made;
    use view::{Op, Transition};
    let (scoped, _, leg) = one_take(10);
    let (_, listing, _, _, _, ask, bid) = eth_market();
    let name = (leg.origin.clone(), leg.listing.clone());
    let mut view = Folded::default();
    let level = |price| BookLevel {
        price,
        qty: leg.quantity.clone(),
    };
    let mut stamp = scoped.menus[0].at;
    stamp.monotonic_ns = 13_303_485_448_681;
    let event = |stream_id| Event::BookSnapshot {
        origin: leg.origin.clone(),
        listing: listing.clone(),
        stream_id,
        extent: BookExtent::Full,
        bids: vec![level(bid.clone())],
        asks: vec![level(ask.clone())],
        sequence: Some(1),
    };
    view.apply(1, stamp, &event(30));
    let mut model = tracked(&view, &leg);
    let index = BookIndex::at(&view);
    let (_, epoch) = index.clocks.continuity(&name).unwrap();
    let span = Some((1, 1_000_000_000));
    assert_eq!(model.activity.span(&name, &index), span);
    let mut ahead = stamp;
    ahead.monotonic_ns += 2_000_000_000;
    // A direct cell can outrun the feed. It cannot add two quiet seconds.
    let mut direct = Folded::default();
    direct.apply(2, ahead, &event(30));
    assert_eq!(model.activity.span(&name, &BookIndex::at(&direct)), span);
    // The subscription that went away was the shadow on another stream.
    let retire = |stream_id| Transition {
        cut: 2,
        stamp,
        ops: vec![Op::RetireSubscription {
            origin: leg.origin.clone(),
            listing: listing.clone(),
            stream_id,
            extent: BookExtent::Full,
        }],
    };
    let initial = model.digest();
    model.transition_books(&view, &retire(31));
    assert_eq!(model.digest(), initial);
    assert_eq!(model.activity.span(&name, &index), span);

    let next = |receipt, monotonic_ns| Made {
        stream_id: 31,
        receipt,
        monotonic_ns,
        wall_ns: stamp.wall_ns,
    };
    view.apply(4, ahead, &event(31));
    let selected = BookIndex::at(&view);
    assert_eq!(model.activity.span(&name, &selected), None);
    model
        .activity
        .publish(&name.0, &listing, epoch, next(3, stamp.monotonic_ns));
    assert_eq!(model.activity.span(&name, &index), None);
    assert_eq!(model.activity.span(&name, &selected), None);
    model
        .activity
        .publish(&name.0, &listing, epoch, next(4, ahead.monotonic_ns));
    let mut encoded = Vec::new();
    model.save(&mut encoded).unwrap();
    let mut copy = Fills::load(&mut encoded.as_slice()).unwrap();
    assert_eq!(
        copy.activity.span(&name, &selected),
        Some((1, 2_000_000_000))
    );
    let close = |stream_id| Transition {
        cut: 5,
        stamp: ahead,
        ops: vec![Op::RetireStreamBooks {
            origin: name.0.clone(),
            stream_id,
        }],
    };
    copy.transition_books(&view, &close(30));
    assert_eq!(copy.digest(), model.digest());
    assert_eq!(
        copy.activity.span(&name, &selected),
        Some((1, 2_000_000_000))
    );
    copy.transition_books(&view, &close(31));
    assert_eq!(copy.activity.span(&name, &selected), None);
    assert_ne!(copy.digest(), model.digest());
    model
        .activity
        .publish(&name.0, &listing, epoch + 1, next(5, ahead.monotonic_ns));
    assert_eq!(model.activity.span(&name, &selected), None);
}
