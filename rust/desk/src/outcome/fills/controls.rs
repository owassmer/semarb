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
            Law::Event { lower, .. } | Law::SequentialFill { lower, .. } => (None, lower.clone()),
            Law::ConditionalFill {
                positive, lower, ..
            }
            | Law::SequentialConditionalFill {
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
    let snapshot = crate::outcome::menu::PricingSnapshot::of_market(view).unwrap();
    let evaluate = |index: &mut FillIndex| {
        let (laws, refusals) = fills
            .price_orders(&snapshot, scoped, &snapshot.index, index, routes, |_| true)
            .unwrap();
        (rows(&laws), refusals)
    };
    let warm = evaluate(index);
    let rebuilt = evaluate(&mut FillIndex::default());
    assert!(warm == rebuilt);
    // The same laws from the cut's owned evidence, read afresh and carried forward unchanged,
    // without retaining any Arc from PricingSnapshot.index (preserving Projector::ready()).
    let before_count = Arc::strong_count(&snapshot.index);
    let fresh = fills.evidence(&FillEvidence::default(), &snapshot, routes);
    assert_eq!(Arc::strong_count(&snapshot.index), before_count);
    let (laws, refusals) = fresh.price_all(scoped, &mut FillIndex::default()).unwrap();
    assert!((rows(&laws), refusals) == warm, "evidence prices as the fold does");
    let carried = fills.evidence(&fresh, &snapshot, routes);
    assert_eq!(Arc::strong_count(&snapshot.index), before_count);
    let (laws, refusals) = carried.price_all(scoped, &mut FillIndex::default()).unwrap();
    assert!((rows(&laws), refusals) == warm, "unchanged entries carried forward price alike");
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
            .touch(&name)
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
    // The step is an observation of the print flow; the windows are untouched.
    let initial = model.activity.digest();
    model.transition_books(&view, &retire(31));
    assert_eq!(model.activity.digest(), initial);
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

/// One socket, two books: BTC-USD as recorded and a second, quiet book on the
/// same socket. Coverage is what the change feed delivered, never more.
mod coverage {
    use super::*;
    use crate::markout::tests::coinbase_book;
    use tape::shm::changes::{Made, Top};
    use view::{LevelOp, LevelUpdate, LifecycleKind, Op, Transition};

    // classified(wire_fact): SI nanoseconds in one second
    const SECOND: u64 = 1_000_000_000;

    struct Socket {
        fold: intake::Fold,
        first: Transition,
        btc: (String, Key),
        quiet: (String, Key),
        btc_listing: exact::name::Agreement,
        quiet_listing: exact::name::Agreement,
        stream_id: u64,
        epoch: u64,
        ask: Q,
        cell: tape::shm::cells::CellRead,
    }

    impl Socket {
        fn new() -> Self {
            let (mut fold, first) = coinbase_book();
            let btc_listing = fold.view().resolved_listing_by_code("coinbase", "BTC-USD").unwrap().agreement;
            let book = fold.folded().market.book("coinbase", &btc_listing).unwrap();
            let (stream_id, epoch) = (book.stream_id, book.epoch);
            let (ask, bid) = (book.asks.first().unwrap(), book.bids.first().unwrap());
            let id = btc_listing.id();
            let quiet_listing = exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"QUIET-USD"));
            let quiet = Transition {
                cut: first.cut + 1,
                stamp: view::Stamp {
                    monotonic_ns: first.stamp.monotonic_ns + SECOND / 2,
                    wall_ns: first.stamp.wall_ns + SECOND / 2,
                },
                ops: vec![Op::Apply {
                    event: Event::BookSnapshot {
                        origin: "coinbase".into(),
                        stream_id,
                        listing: quiet_listing.clone(),
                        extent: BookExtent::Full,
                        bids: vec![bid],
                        asks: vec![ask.clone()],
                        // Numbered on its socket, as every Coinbase book is: only a
                        // sequenced book borrows its socket's newer publications.
                        sequence: Some(1),
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            fold.folded_mut().apply_transition(&quiet);
            Self {
                btc: ("coinbase".to_owned(), scoped_key(btc_listing.id())),
                quiet: ("coinbase".to_owned(), scoped_key(quiet_listing.id())),
                cell: tape::shm::cells::CellRead { stream_id, epoch, ..Default::default() },
                fold,
                first,
                btc_listing,
                quiet_listing,
                stream_id,
                epoch,
                ask: ask.price,
            }
        }

        /// The ordered feed's report of one book changed at `seconds`.
        fn change(&self, listing: &exact::name::Agreement, cut: u64, seconds: u64) -> Observed<'_> {
            Observed::Book {
                depth: &self.cell,
                slot: 0,
                listing: Arc::new(listing.clone()),
                origin: "coinbase".into(),
                made: Made {
                    receipt: cut,
                    stream_id: self.stream_id,
                    monotonic_ns: self.first.stamp.monotonic_ns + seconds * SECOND,
                    wall_ns: self.first.stamp.wall_ns + seconds * SECOND,
                },
                top: Top { epoch: self.epoch, held: true, ask: None, bid: None },
            }
        }

        /// Apply a BTC-USD ask change at `seconds` to the market the clocks read.
        fn update(&mut self, cut: u64, seconds: u64, sequence: u64) -> BookIndex {
            let delta = Transition {
                cut,
                stamp: view::Stamp {
                    monotonic_ns: self.first.stamp.monotonic_ns + seconds * SECOND,
                    wall_ns: self.first.stamp.wall_ns + seconds * SECOND,
                },
                ops: vec![Op::Apply {
                    event: Event::BookUpdates {
                        origin: "coinbase".into(),
                        stream_id: self.stream_id,
                        listing: self.btc_listing.clone(),
                        sequence: Some(sequence),
                        updates: vec![LevelUpdate {
                            side: Side::Sell,
                            price: self.ask.clone(),
                            qty: Q::from_u64(sequence),
                            op: LevelOp::SetLevel,
                        }],
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            self.fold.folded_mut().apply_transition(&delta);
            BookIndex::at(self.fold.folded())
        }

        fn gap(run: u64, from: u64, to: u64) -> Observed<'static> {
            Observed::Discontinuity { run, from, to }
        }
    }

    /// Both books observed from their first publications, BTC-USD changed once a second in.
    fn observed() -> (Socket, Fills, BookIndex) {
        let mut socket = Socket::new();
        let mut fills = Fills::default();
        fills.market_change(&Socket::gap(2, 0, 0));
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut, 0));
        fills.market_change(&socket.change(&socket.quiet_listing.clone(), socket.first.cut + 1, 0));
        let books = socket.update(socket.first.cut + 2, 1, 25);
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut + 2, 1));
        (socket, fills, books)
    }

    #[test]
    fn nothing_skipped_keeps_every_window_exactly() {
        let (socket, mut fills, books) = observed();
        let held = fills.clone();
        assert_eq!(fills.activity.span(&socket.btc, &books), Some((1, SECOND)));
        assert_eq!(fills.activity.span(&socket.quiet, &books), Some((0, SECOND)));
        // A reader resumed where the root left it states an empty interval.
        fills.market_change(&Socket::gap(2, 9, 9));
        assert_eq!(fills.digest(), held.digest());
        assert_eq!(fills.activity.span(&socket.btc, &books), Some((1, SECOND)));
        assert_eq!(fills.activity.span(&socket.quiet, &books), Some((0, SECOND)));
    }

    #[test]
    fn skipped_changes_bank_coverage_and_no_window_spans_them() {
        let (mut socket, mut fills, _) = observed();
        // Changes 9..12 of run 2 were not delivered: from one second to three.
        fills.market_change(&Socket::gap(2, 9, 12));
        let books = socket.update(socket.first.cut + 3, 3, 26);
        assert_eq!(fills.activity.span(&socket.btc, &books), None);
        assert_eq!(fills.activity.span(&socket.quiet, &books), None);
        // The socket resumes at three seconds; its next change comes at four.
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut + 3, 3));
        assert_eq!(fills.activity.span(&socket.btc, &books), None);
        let books = socket.update(socket.first.cut + 4, 4, 27);
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut + 4, 4));
        // Before the gap one change in one second; after it one in one second.
        // Spanning the gap would state two changes over four seconds.
        assert_eq!(fills.activity.span(&socket.btc, &books), Some((2, 2 * SECOND)));
        // The quiet book changed in neither span. Its own coverage resumes
        // with its socket, not before: one second before, one after.
        assert_eq!(fills.activity.span(&socket.quiet, &books), Some((0, 2 * SECOND)));
    }

    #[test]
    fn a_new_run_closes_every_window_even_with_nothing_skipped() {
        let (mut socket, mut fills, _) = observed();
        fills.market_change(&Socket::gap(3, 0, 0));
        let books = socket.update(socket.first.cut + 3, 2, 26);
        assert_eq!(fills.activity.span(&socket.btc, &books), None);
        assert_eq!(fills.activity.span(&socket.quiet, &books), None);
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut + 3, 2));
        let books = socket.update(socket.first.cut + 4, 3, 27);
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut + 4, 3));
        // The new run's own second pooled with the old run's second.
        assert_eq!(fills.activity.span(&socket.btc, &books), Some((2, 2 * SECOND)));
        // A book the new run has not published stays unobserved.
        assert_eq!(fills.activity.span(&socket.quiet, &books), None);
    }

    #[test]
    fn a_restated_lifecycle_is_no_change_in_tape_order() {
        let mut socket = Socket::new();
        let mut full = Fills::default();
        let at = socket.first.stamp;
        let state = |cut: u64, kind: LifecycleKind, detail: &str, listing: &exact::name::Agreement| Transition {
            cut,
            stamp: at,
            ops: vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "coinbase".into(),
                    target: listing.clone(),
                    kind,
                    detail: detail.to_owned(),
                    effective_at: None,
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        };
        let listing = socket.btc_listing.clone();
        let opened = state(socket.first.cut, LifecycleKind::Activated, "online", &listing);
        full.transition_books(socket.fold.folded(), &opened);
        full.transition_books(socket.fold.folded(), &socket.first);
        let books = socket.update(socket.first.cut + 2, 1, 25);
        let delta = Transition {
            cut: socket.first.cut + 2,
            stamp: view::Stamp {
                monotonic_ns: socket.first.stamp.monotonic_ns + SECOND,
                wall_ns: socket.first.stamp.wall_ns + SECOND,
            },
            ops: vec![Op::Apply {
                event: Event::BookUpdates {
                    origin: "coinbase".into(),
                    stream_id: socket.stream_id,
                    listing: listing.clone(),
                    sequence: Some(25),
                    updates: Vec::new(),
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        };
        full.transition_books(socket.fold.folded(), &delta);
        let observed = full.activity.span(&socket.btc, &books);
        assert_eq!(observed, Some((1, SECOND)));
        // The venue restates the same lifecycle with every book message.
        full.transition_books(socket.fold.folded(), &opened);
        assert_eq!(full.activity.span(&socket.btc, &books), observed);
        // The cells path never holds these statements: neither may a checkpoint.
        let mut unstated = full.clone();
        unstated.activity.stated.clear();
        let (mut held, mut bare) = (Vec::new(), Vec::new());
        full.save(&mut held).unwrap();
        unstated.save(&mut bare).unwrap();
        assert_eq!(held, bare);
        assert!(Fills::load(&mut held.as_slice()).unwrap().activity.stated.is_empty());
        // A different statement is a change: the window's history ends.
        full.transition_books(socket.fold.folded(), &state(socket.first.cut + 3, LifecycleKind::Halted, "halted", &listing));
        assert_eq!(full.activity.span(&socket.btc, &books), None);
    }

    #[test]
    fn an_unsequenced_quiet_book_gains_no_coverage_from_its_socket_neighbour() {
        let mut socket = Socket::new();
        let id = socket.btc_listing.id();
        let unseq_listing = exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"UNSEQ-USD"));
        let book = socket.fold.folded().market.book("coinbase", &socket.btc_listing).unwrap();
        let (ask, bid) = (book.asks.first().unwrap(), book.bids.first().unwrap());
        let unseq_open = Transition {
            cut: socket.first.cut + 2,
            stamp: socket.first.stamp,
            ops: vec![Op::Apply {
                event: Event::BookSnapshot {
                    origin: "coinbase".into(),
                    stream_id: socket.stream_id,
                    listing: unseq_listing.clone(),
                    extent: BookExtent::Full,
                    bids: vec![bid],
                    asks: vec![ask],
                    sequence: None,
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        };
        socket.fold.folded_mut().apply_transition(&unseq_open);
        let unseq_name = ("coinbase".to_owned(), scoped_key(unseq_listing.id()));
        let mut fills = Fills::default();
        fills.market_change(&socket.change(&socket.btc_listing, socket.first.cut, 0));
        fills.market_change(&socket.change(&socket.quiet_listing, socket.first.cut + 1, 0));
        fills.market_change(&socket.change(&unseq_listing, socket.first.cut + 2, 0));
        // The active neighbour updates 3 s later on the same socket.
        let books = socket.update(socket.first.cut + 3, 3, 25);
        fills.market_change(&socket.change(&socket.btc_listing, socket.first.cut + 3, 3));
        // The sequenced quiet book borrows its socket's continuous clock; the unsequenced one
        // (matching PMUS marketData) never borrows neighbour updates and gains zero coverage.
        assert_eq!(fills.activity.span(&socket.quiet, &books), Some((0, 3 * SECOND)));
        assert_eq!(fills.activity.span(&unseq_name, &books), None);
    }
}
