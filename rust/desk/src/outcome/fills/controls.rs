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

#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
struct Made {
    stream_id: u64,
    receipt: u64,
    wall_ns: u64,
    monotonic_ns: u64,
}

#[derive(Clone, Copy, Default)]
#[allow(dead_code)]
struct Top {
    epoch: u64,
    held: bool,
    bid: Option<u64>,
    ask: Option<u64>,
}

#[derive(Default)]
#[allow(dead_code)]
struct CellRead {
    stream_id: u64,
    epoch: u64,
}

#[allow(dead_code)]
struct SeriesName {
    party: Key,
    quantity: Key,
    label: Vec<u8>,
}

#[allow(dead_code)]
struct SeriesTick {
    name: Arc<SeriesName>,
    unit: Arc<exact::unit::UnitSpec>,
    value: Q,
    valid_ns: Option<u64>,
    made: Made,
}

#[allow(dead_code)]
enum Observed<'a> {
    Book {
        slot: u32,
        origin: Arc<str>,
        listing: Arc<exact::name::Agreement>,
        top: Top,
        made: Made,
        depth: &'a CellRead,
    },
    Ended {
        origin: Arc<str>,
        listing: Arc<exact::name::Agreement>,
        made: Made,
    },
    Discontinuity {
        run: u64,
        from: u64,
        to: u64,
    },
    Series(SeriesTick),
}

trait TestMarketChange {
    fn market_change(&mut self, change: &Observed<'_>);
}

impl TestMarketChange for Fills {
    fn market_change(&mut self, change: &Observed<'_>) {
        match change {
            Observed::Book { origin, listing, top, made, depth, .. } => {
                self.flow.start(made.monotonic_ns);
                if top.held && depth.stream_id == made.stream_id {
                    self.activity.publish(
                        origin,
                        listing,
                        top.epoch,
                        super::activity::Made {
                            stream_id: made.stream_id,
                            receipt: made.receipt,
                            monotonic_ns: made.monotonic_ns,
                        },
                    );
                } else {
                    self.activity.retire(origin, listing);
                }
            }
            Observed::Ended { origin, listing, made } => {
                self.flow.start(made.monotonic_ns);
                self.activity.retire(origin, listing);
            }
            Observed::Discontinuity { run, from, to } => {
                if self.activity.discontinuity(*run, from < to) {
                    self.flow.gap();
                    self.open.clear();
                }
            }
            Observed::Series(tick) => {
                self.flow.start(tick.made.monotonic_ns);
                let value = tick.unit.quantity(&tick.value);
                self.activity.series_tick(
                    &tick.name.party,
                    &tick.name.quantity,
                    tick.made.monotonic_ns,
                    &value,
                );
            }
        }
    }
}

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
            .price_orders(&snapshot, scoped, &snapshot.index, index, routes, |_, _| true, |_, _| Vec::new())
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
    // Boundary CoW snapshot materialized off-lock must match `evidence()` bit-for-bit both cold
    // and incrementally across cuts.
    let snap1 = fills.boundary_snapshot(None);
    let from_snap1 = snap1.into_evidence(&FillEvidence::default(), &snapshot, routes);
    assert_eq!(Arc::strong_count(&snapshot.index), before_count);
    let (laws, refusals) = from_snap1.price_all(scoped, &mut FillIndex::default()).unwrap();
    assert!((rows(&laws), refusals) == warm, "cold boundary_snapshot matches fold");
    let snap2 = fills.boundary_snapshot(Some(&snap1));
    let from_snap2 = snap2.into_evidence(&from_snap1, &snapshot, routes);
    assert_eq!(Arc::strong_count(&snapshot.index), before_count);
    let (laws, refusals) = from_snap2.price_all(scoped, &mut FillIndex::default()).unwrap();
    assert!((rows(&laws), refusals) == warm, "incremental boundary_snapshot matches fold");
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
    let depth = CellRead { stream_id, epoch };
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
        origin: name.0.clone().into(),
        listing: Arc::new(listing),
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

    let next = |receipt, monotonic_ns| super::activity::Made {
        stream_id: 31,
        receipt,
        monotonic_ns,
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
        cell: CellRead,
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
                cell: CellRead { stream_id, epoch },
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
    fn an_unsequenced_quiet_book_on_an_unbroken_push_socket_resolves_continuous_coverage_and_fails_closed_on_gap() {
        let mut socket = Socket::new();
        let id = socket.btc_listing.id();
        let unseq_listing = exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"UNSEQ-USD"));
        let rest_listing = exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"REST-USD"));
        let book = socket.fold.folded().market.book("coinbase", &socket.btc_listing).unwrap();
        let (ask, bid) = (book.asks.first().unwrap(), book.bids.first().unwrap());
        let unseq_open = Transition {
            cut: socket.first.cut + 2,
            stamp: socket.first.stamp,
            ops: vec![
                Op::Apply {
                    event: Event::BookSnapshot {
                        origin: "coinbase".into(),
                        stream_id: socket.stream_id,
                        listing: unseq_listing.clone(),
                        extent: BookExtent::Full,
                        bids: vec![bid.clone()],
                        asks: vec![ask.clone()],
                        sequence: None,
                    },
                    sequenced: false,
                    sending_wall_ns: None,
                },
                Op::Apply {
                    event: Event::BookSnapshot {
                        origin: "coinbase".into(),
                        stream_id: 0,
                        listing: rest_listing.clone(),
                        extent: BookExtent::Full,
                        bids: vec![bid],
                        asks: vec![ask],
                        sequence: None,
                    },
                    sequenced: false,
                    sending_wall_ns: None,
                },
            ],
        };
        socket.fold.folded_mut().apply_transition(&unseq_open);
        let unseq_name = ("coinbase".to_owned(), scoped_key(unseq_listing.id()));
        let rest_name = ("coinbase".to_owned(), scoped_key(rest_listing.id()));
        let mut fills = Fills::default();
        fills.market_change(&Socket::gap(2, 0, 0));
        fills.market_change(&socket.change(&socket.btc_listing, socket.first.cut, 0));
        fills.market_change(&socket.change(&socket.quiet_listing, socket.first.cut + 1, 0));
        fills.market_change(&socket.change(&unseq_listing, socket.first.cut + 2, 0));
        fills.market_change(&Observed::Book {
            origin: "coinbase".into(),
            slot: 99,
            listing: Arc::new(rest_listing),
            made: Made {
                receipt: socket.first.cut + 2,
                stream_id: 0,
                monotonic_ns: socket.first.stamp.monotonic_ns,
                wall_ns: socket.first.stamp.wall_ns,
            },
            top: Top { epoch: 0, held: true, bid: None, ask: None },
            depth: &CellRead::default(),
        });
        // The active neighbour updates 3 s later on the same unbroken push socket.
        let books = socket.update(socket.first.cut + 3, 3, 25);
        fills.market_change(&socket.change(&socket.btc_listing, socket.first.cut + 3, 3));
        // Both sequenced and unsequenced books on an unbroken live TCP/TLS push socket
        // (matching PMUS ws/markets and IBKR TWS) observe `(0, 3s)` of unbroken silence,
        // while a non-stream REST snapshot (`stream_id == 0`) still gains zero coverage.
        assert_eq!(fills.activity.span(&socket.quiet, &books), Some((0, 3 * SECOND)));
        assert_eq!(fills.activity.span(&unseq_name, &books), Some((0, 3 * SECOND)));
        assert_eq!(fills.activity.span(&rest_name, &books), None);
        // Adversarial: once the push stream suffers a gap, the unsequenced book fails closed.
        fills.market_change(&Socket::gap(2, 10, 12));
        assert_eq!(fills.activity.span(&unseq_name, &books), None);
    }

    #[test]
    fn trigger_conditioned_depletion_tightens_post_jump_floor_matches_replay_and_banks_across_gaps() {
        use exact::{
            name::{Asset, Party, Quantity, Scoped as NameScoped},
            num::{PosMag, PosQ, Sign},
            unit::{Dimension, UnitSpec},
        };
        use view::{LevelOp, LevelUpdate, Op, Transition};

        let (mut scoped, _, leg) = one_take(10);
        let (_, listing, _, _, _, ask, bid) = eth_market();
        let name = (leg.origin.clone(), leg.listing.clone());
        let base_ns: u64 = 13_303_400_000_000;
        let stream_id: u64 = 30;
        let party = Party::of(NameScoped::of(b"publisher", b"cfbenchmarks"));
        let quantity = Quantity::of(NameScoped::of(b"cfbenchmarks", b"BRTI"));
        let series_key = (scoped_key(party.id()), scoped_key(quantity.id()));
        let other_series = (
            scoped_key(party.id()),
            (b"cfbenchmarks".to_vec(), b"ETHUSD_RTI".to_vec()),
        );
        let unit = UnitSpec::of(
            Dimension::Asset {
                asset: Asset::of(NameScoped::of(b"currency", b"USD")),
            },
            exact::unit::Denominator::One,
            PosQ::one(),
        );
        let series_name = Arc::new(SeriesName {
            party: series_key.0.clone(),
            quantity: series_key.1.clone(),
            label: b"spot".to_vec(),
        });
        let unit_arc = Arc::new(unit.clone());
        let q_cents = |cents: u64| {
            Q::from_u64_ratio(Sign::Pos, cents, PosMag::from_u64(100).unwrap())
        };

        let mut view = Folded::default();
        let mut live = Fills::default();
        let mut replay = Fills::default();
        let mut cut: u64 = 1;
        let open_tr = Transition {
            cut,
            stamp: view::Stamp {
                monotonic_ns: base_ns,
                wall_ns: base_ns,
            },
            ops: vec![Op::Apply {
                event: Event::BookSnapshot {
                    origin: leg.origin.clone(),
                    listing: listing.clone(),
                    stream_id,
                    extent: BookExtent::Full,
                    bids: vec![BookLevel {
                        price: bid.clone(),
                        qty: leg.quantity.clone(),
                    }],
                    asks: vec![BookLevel {
                        price: ask.clone(),
                        qty: leg.quantity.clone(),
                    }],
                    sequence: Some(1),
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        };
        view.apply_transition(&open_tr);
        let epoch = view.market.book(&leg.origin, &listing).unwrap().epoch;
        let depth = CellRead {
            stream_id,
            epoch,
        };
        let top = Top {
            epoch,
            held: true,
            ask: None,
            bid: None,
        };
        replay.transition_books(&view, &open_tr);
        live.market_change(&Observed::Book {
            slot: 0,
            origin: Arc::from(leg.origin.as_str()),
            listing: Arc::new(listing.clone()),
            top,
            made: Made {
                receipt: cut,
                stream_id,
                monotonic_ns: base_ns,
                wall_ns: base_ns,
            },
            depth: &depth,
        });

        let push_tick = |cut: &mut u64,
                         view: &mut Folded,
                         live: &mut Fills,
                         replay: &mut Fills,
                         offset_ns: u64,
                         cents: u64| {
            *cut += 1;
            let c = *cut;
            let t = base_ns + offset_ns;
            let value = q_cents(cents);
            let tr = Transition {
                cut: c,
                stamp: view::Stamp {
                    monotonic_ns: t,
                    wall_ns: t,
                },
                ops: vec![Op::Apply {
                    event: Event::StreamTick {
                        party: party.clone(),
                        quantity: quantity.clone(),
                        stream_label: "spot".into(),
                        value: value.clone(),
                        valid_at: None,
                        unit: unit.clone(),
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            view.apply_transition(&tr);
            replay.transition_books(view, &tr);
            live.market_change(&Observed::Series(SeriesTick {
                name: Arc::clone(&series_name),
                unit: Arc::clone(&unit_arc),
                value,
                valid_ns: None,
                made: Made {
                    receipt: c,
                    stream_id: 99,
                    monotonic_ns: t,
                    wall_ns: t,
                },
            }));
        };

        let mut seq: u64 = 1;
        let mut push_book = |cut: &mut u64,
                             view: &mut Folded,
                             live: &mut Fills,
                             replay: &mut Fills,
                             offset_ns: u64| {
            *cut += 1;
            let c = *cut;
            seq += 1;
            let t = base_ns + offset_ns;
            let tr = Transition {
                cut: c,
                stamp: view::Stamp {
                    monotonic_ns: t,
                    wall_ns: t,
                },
                ops: vec![Op::Apply {
                    event: Event::BookUpdates {
                        origin: leg.origin.clone(),
                        stream_id,
                        listing: listing.clone(),
                        sequence: Some(seq),
                        updates: vec![LevelUpdate {
                            side: Side::Sell,
                            price: ask.clone(),
                            qty: leg.quantity.clone(),
                            op: LevelOp::SetLevel,
                        }],
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            };
            view.apply_transition(&tr);
            replay.transition_books(view, &tr);
            live.market_change(&Observed::Book {
                slot: 0,
                origin: Arc::from(leg.origin.as_str()),
                listing: Arc::new(listing.clone()),
                top,
                made: Made {
                    receipt: c,
                    stream_id,
                    monotonic_ns: t,
                    wall_ns: t,
                },
                depth: &depth,
            });
        };

        // 16 calm 1-second returns (+1/-1 cent around $100.00) establish causal variance with 0 triggers.
        for i in 0..=16u64 {
            let cents = if i % 2 == 0 { 10_000 } else { 10_001 };
            push_tick(&mut cut, &mut view, &mut live, &mut replay, i * SECOND, cents);
        }
        // One quiet book update at 18 s: unconditional exposure = (1, 18 s), zero triggers.
        push_book(&mut cut, &mut view, &mut live, &mut replay, 18 * SECOND);
        assert_eq!(live.digest(), replay.digest());
        assert!(live.activity.trigger_windows().is_empty());

        // +1.5% shock at 20 s (>> 3 sigma) opens a [20 s, 25 s] post-jump race window.
        push_tick(&mut cut, &mut view, &mut live, &mut replay, 20 * SECOND, 10_150);
        // 4 rapid book depletions during [20 s, 22 s] (cond rate = 4 events / 2 s vs uncond 5 / 22 s).
        for ms in [20_200u64, 20_600, 21_200, 22_000] {
            push_book(&mut cut, &mut view, &mut live, &mut replay, ms * 1_000_000);
        }
        assert_eq!(live.digest(), replay.digest());

        let routes = timings().before(3);
        let snapshot = crate::outcome::menu::PricingSnapshot::of_market(&view).unwrap();
        let mut eval = |fills: &Fills, at_offset_ns: u64, streams: Vec<activity::SeriesKey>| {
            scoped.menus[0].at = view::Stamp {
                monotonic_ns: base_ns + at_offset_ns,
                wall_ns: base_ns + at_offset_ns,
            };
            let (live_laws, live_ref) = fills
                .price_orders(
                    &snapshot,
                    &scoped,
                    &snapshot.index,
                    &mut FillIndex::default(),
                    &routes,
                    |_, _| true,
                    |_, _| streams.clone(),
                )
                .unwrap();
            let before_arc = Arc::strong_count(&snapshot.index);
            let fresh = fills.evidence(&FillEvidence::default(), &snapshot, &routes);
            assert_eq!(Arc::strong_count(&snapshot.index), before_arc);
            let (ev_laws, ev_ref) = fresh
                .price_all_with_streams(&scoped, &mut FillIndex::default(), |_| streams.clone())
                .unwrap();
            assert!((rows(&ev_laws), &ev_ref) == (rows(&live_laws), &live_ref));
            let carried = fills.evidence(&fresh, &snapshot, &routes);
            assert_eq!(Arc::strong_count(&snapshot.index), before_arc);
            let (c_laws, c_ref) = carried
                .price_all_with_streams(&scoped, &mut FillIndex::default(), |_| streams.clone())
                .unwrap();
            assert!((rows(&c_laws), &c_ref) == (rows(&live_laws), &live_ref));
            rows(&live_laws)[0].1.clone()
        };

        // Inside [20 s, 25 s]: coupled BRTI book gets strictly tighter post-jump floor than uncoupled/other series.
        let raced = eval(&live, 22_100_000_000, vec![series_key.clone()]);
        let raced_replay = eval(&replay, 22_100_000_000, vec![series_key.clone()]);
        assert!(raced == raced_replay);
        let calm_other = eval(&live, 22_100_000_000, vec![other_series]);
        let calm_none = eval(&live, 22_100_000_000, Vec::new());
        assert!(calm_other == calm_none);
        assert!(
            raced.compare(&calm_none) == Cmp::Less,
            "post-jump triggered floor must be strictly below unconditional floor"
        );
        // Once the 5 s trigger window expires (26 s > 25 s), coupled book returns to unconditional lambda.
        let expired = eval(&live, 26_000_000_000, vec![series_key.clone()]);
        let expired_none = eval(&live, 26_000_000_000, Vec::new());
        assert!(expired == expired_none);

        // Checkpoint round-trip preserves exact digest and trigger-conditioned bounds.
        let mut bytes = Vec::new();
        live.save(&mut bytes).unwrap();
        let restored = Fills::load(&mut bytes.as_slice()).unwrap();
        assert_eq!(restored.digest(), live.digest());
        assert!(eval(&restored, 22_100_000_000, vec![series_key.clone()]) == raced);

        // Adversarial gap-banking control: discontinuity at 22 s INSIDE [20 s, 25 s] banks exact (4, 2 s),
        // terminates the open trigger interval so a 60 s gap never dilutes conditional exposure,
        // and prevents a bogus cross-gap jump on the first tick after recovery.
        live.market_change(&Observed::Discontinuity {
            run: 1,
            from: 0,
            to: 0,
        });
        // Establish run 1 before the in-run gap, replay the identical sequence cleanly on `gapped`.
        let mut gapped = Fills::default();
        gapped.market_change(&Observed::Discontinuity {
            run: 7,
            from: 0,
            to: 0,
        });
        let mut gview = Folded::default();
        let mut gcut = 1u64;
        let gopen = Transition {
            cut: gcut,
            stamp: view::Stamp {
                monotonic_ns: base_ns,
                wall_ns: base_ns,
            },
            ops: open_tr.ops.clone(),
        };
        gview.apply_transition(&gopen);
        gapped.market_change(&Observed::Book {
            slot: 0,
            origin: Arc::from(leg.origin.as_str()),
            listing: Arc::new(listing.clone()),
            top,
            made: Made {
                receipt: gcut,
                stream_id,
                monotonic_ns: base_ns,
                wall_ns: base_ns,
            },
            depth: &depth,
        });
        for i in 0..=16u64 {
            gcut += 1;
            let t = base_ns + i * SECOND;
            let cents = if i % 2 == 0 { 10_000 } else { 10_001 };
            gapped.market_change(&Observed::Series(SeriesTick {
                name: Arc::clone(&series_name),
                unit: Arc::clone(&unit_arc),
                value: q_cents(cents),
                valid_ns: None,
                made: Made {
                    receipt: gcut,
                    stream_id: 99,
                    monotonic_ns: t,
                    wall_ns: t,
                },
            }));
        }
        // Jump at 20 s + 4 updates through 22 s.
        gcut += 1;
        gapped.market_change(&Observed::Series(SeriesTick {
            name: Arc::clone(&series_name),
            unit: Arc::clone(&unit_arc),
            value: q_cents(10_150),
            valid_ns: None,
            made: Made {
                receipt: gcut,
                stream_id: 99,
                monotonic_ns: base_ns + 20 * SECOND,
                wall_ns: base_ns + 20 * SECOND,
            },
        }));
        let mut gseq = 1u64;
        for ms in [20_200u64, 20_600, 21_200, 22_000] {
            gcut += 1;
            gseq += 1;
            let t = base_ns + ms * 1_000_000;
            gview.apply_transition(&Transition {
                cut: gcut,
                stamp: view::Stamp {
                    monotonic_ns: t,
                    wall_ns: t,
                },
                ops: vec![Op::Apply {
                    event: Event::BookUpdates {
                        origin: leg.origin.clone(),
                        stream_id,
                        listing: listing.clone(),
                        sequence: Some(gseq),
                        updates: vec![LevelUpdate {
                            side: Side::Sell,
                            price: ask.clone(),
                            qty: leg.quantity.clone(),
                            op: LevelOp::SetLevel,
                        }],
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            });
            gapped.market_change(&Observed::Book {
                slot: 0,
                origin: Arc::from(leg.origin.as_str()),
                listing: Arc::new(listing.clone()),
                top,
                made: Made {
                    receipt: gcut,
                    stream_id,
                    monotonic_ns: t,
                    wall_ns: t,
                },
                depth: &depth,
            });
        }
        // Gap right inside the [20 s, 25 s] trigger window!
        gapped.market_change(&Observed::Discontinuity {
            run: 7,
            from: 50,
            to: 80,
        });
        assert!(gapped.activity.trigger_windows().is_empty());

        // Resume 60 seconds later at 82 s; massive +10% move across the gap must NOT trigger.
        gcut += 1;
        gseq += 1;
        let resume_t = base_ns + 82 * SECOND;
        gview.apply_transition(&Transition {
            cut: gcut,
            stamp: view::Stamp {
                monotonic_ns: resume_t,
                wall_ns: resume_t,
            },
            ops: vec![Op::Apply {
                event: Event::BookUpdates {
                    origin: leg.origin.clone(),
                    stream_id,
                    listing: listing.clone(),
                    sequence: Some(gseq),
                    updates: vec![LevelUpdate {
                        side: Side::Sell,
                        price: ask.clone(),
                        qty: leg.quantity.clone(),
                        op: LevelOp::SetLevel,
                    }],
                },
                sequenced: true,
                sending_wall_ns: None,
            }],
        });
        gapped.market_change(&Observed::Book {
            slot: 0,
            origin: Arc::from(leg.origin.as_str()),
            listing: Arc::new(listing.clone()),
            top,
            made: Made {
                receipt: gcut,
                stream_id,
                monotonic_ns: resume_t,
                wall_ns: resume_t,
            },
            depth: &depth,
        });
        gcut += 1;
        gapped.market_change(&Observed::Series(SeriesTick {
            name: Arc::clone(&series_name),
            unit: Arc::clone(&unit_arc),
            value: q_cents(11_200),
            valid_ns: None,
            made: Made {
                receipt: gcut,
                stream_id: 99,
                monotonic_ns: resume_t,
                wall_ns: resume_t,
            },
        }));
        assert!(
            gapped.activity.trigger_windows().is_empty(),
            "first tick after a gap must re-anchor without firing a cross-gap jump"
        );

        // Fresh genuine jump at 84 s (+5% over 2 s), followed by 2 book changes over [84 s, 85 s].
        gcut += 1;
        gapped.market_change(&Observed::Series(SeriesTick {
            name: Arc::clone(&series_name),
            unit: Arc::clone(&unit_arc),
            value: q_cents(11_760),
            valid_ns: None,
            made: Made {
                receipt: gcut,
                stream_id: 99,
                monotonic_ns: base_ns + 84 * SECOND,
                wall_ns: base_ns + 84 * SECOND,
            },
        }));
        for ms in [84_400u64, 85_000] {
            gcut += 1;
            gseq += 1;
            let t = base_ns + ms * 1_000_000;
            gview.apply_transition(&Transition {
                cut: gcut,
                stamp: view::Stamp {
                    monotonic_ns: t,
                    wall_ns: t,
                },
                ops: vec![Op::Apply {
                    event: Event::BookUpdates {
                        origin: leg.origin.clone(),
                        stream_id,
                        listing: listing.clone(),
                        sequence: Some(gseq),
                        updates: vec![LevelUpdate {
                            side: Side::Sell,
                            price: ask.clone(),
                            qty: leg.quantity.clone(),
                            op: LevelOp::SetLevel,
                        }],
                    },
                    sequenced: true,
                    sending_wall_ns: None,
                }],
            });
            gapped.market_change(&Observed::Book {
                slot: 0,
                origin: Arc::from(leg.origin.as_str()),
                listing: Arc::new(listing.clone()),
                top,
                made: Made {
                    receipt: gcut,
                    stream_id,
                    monotonic_ns: t,
                    wall_ns: t,
                },
                depth: &depth,
            });
        }
        let gbooks = BookIndex::at(&gview);
        let (_, cond, _) = gapped.activity.span_and_triggered(
            &name,
            std::slice::from_ref(&series_key),
            &gbooks,
            base_ns + 85 * SECOND,
        );
        // Exact banked pre-gap (4 events, 2 s) + post-gap (2 events, 1 s) = (6 events, 3 s):
        // zero nanoseconds of the 60 s gap diluted the conditional exposure!
        assert_eq!(cond, Some((6, 3 * SECOND)));
    }

    #[test]
    fn incremental_fill_evidence_and_cold_template_match_live_across_clocks_rep_retirement_and_gaps() {
        use crate::outcome::{
            menu::{PricingSnapshot, Projector},
            world::{BankrollState, PoolAccount},
        };
        use exact::schema::{BookExtent, BookLevel};
        use view::{Event, LevelOp, LevelUpdate, Op, Transition};

        let mut socket = Socket::new();
        let btc_res = socket
            .fold
            .view()
            .resolved_listing_by_code("coinbase", "BTC-USD")
            .unwrap();
        let delivery = intake::forecast::delivery(socket.fold.view(), &btc_res)
            .unwrap()
            .unwrap();
        let quote_asset = scoped_key(delivery.exchange.quote.id());
        let mut funds = BankrollState::new(quote_asset.clone(), vec![], vec![], vec![]).unwrap();
        funds.pools.push(PoolAccount {
            origin: "coinbase".into(),
            account: "account".into(),
            asset: quote_asset,
            available_cash: Q::from_u64(10_000),
            maintenance_floor: Q::zero(),
            numeraire_rate: Q::one(),
        });
        let funds = Arc::new(funds);

        // Declare QUIET-USD and an unsequenced pair (UNSEQ-USD + UNSEQ-NOISY on stream_id + 1)
        // so Projector projects all 4 books with incrementing live snapshot_id.
        let id = socket.btc_listing.id();
        let unseq_listing =
            exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"UNSEQ-USD"));
        let unseq_other =
            exact::name::Agreement::of(exact::name::Scoped::of(id.registry(), b"UNSEQ-NOISY"));
        let unseq_stream = socket.stream_id + 1;
        let btc_book = socket
            .fold
            .folded()
            .market
            .book("coinbase", &socket.btc_listing)
            .unwrap()
            .clone();
        let bid = btc_book.bids.first().unwrap();
        let ask = btc_book.asks.first().unwrap();
        let t0 = socket.first.stamp.monotonic_ns;
        let mut cut = socket.first.cut + 2;
        let decl_op = |listing: &exact::name::Agreement| Op::Apply {
            event: Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: btc_res.constituting_source.clone(),
                params: btc_res.params.clone(),
                legs: Vec::new(),
            },
            sequenced: false,
            sending_wall_ns: None,
        };
        let setup = Transition {
            cut,
            stamp: view::Stamp {
                monotonic_ns: t0 + SECOND,
                wall_ns: t0 + SECOND,
            },
            ops: vec![
                decl_op(&socket.quiet_listing),
                decl_op(&unseq_listing),
                decl_op(&unseq_other),
                Op::Apply {
                    event: Event::BookSnapshot {
                        origin: "coinbase".into(),
                        stream_id: unseq_stream,
                        listing: unseq_listing.clone(),
                        extent: BookExtent::Full,
                        bids: vec![bid.clone()],
                        asks: vec![ask.clone()],
                        sequence: None,
                    },
                    sequenced: false,
                    sending_wall_ns: None,
                },
                Op::Apply {
                    event: Event::BookSnapshot {
                        origin: "coinbase".into(),
                        stream_id: unseq_stream,
                        listing: unseq_other.clone(),
                        extent: BookExtent::Full,
                        bids: vec![bid.clone()],
                        asks: vec![ask.clone()],
                        sequence: None,
                    },
                    sequenced: false,
                    sending_wall_ns: None,
                },
            ],
        };
        socket.fold.folded_mut().apply_transition(&setup);

        let mut fills = Fills::default();
        fills.market_change(&Socket::gap(2, 0, 0));
        fills.market_change(&socket.change(&socket.btc_listing.clone(), socket.first.cut, 0));
        fills.market_change(&socket.change(&socket.quiet_listing.clone(), socket.first.cut + 1, 0));
        let unseq_cell = CellRead {
            stream_id: unseq_stream,
            epoch: 0,
        };
        for l in [&unseq_listing, &unseq_other] {
            fills.market_change(&Observed::Book {
                depth: &unseq_cell,
                slot: 0,
                listing: Arc::new(l.clone()),
                origin: "coinbase".into(),
                made: Made {
                    receipt: cut,
                    stream_id: unseq_stream,
                    monotonic_ns: t0 + SECOND,
                    wall_ns: t0 + SECOND,
                },
                top: Top { epoch: 0, held: true, ask: None, bid: None },
            });
        }
        fills.start_flow(t0);
        fills.print(
            "coinbase",
            scoped_key(socket.quiet_listing.id()),
            Some(Side::Buy),
            &ask.price,
            &Q::from_u64(5),
        );

        let routes = timings().before(3);
        let mut projector = Projector::default();
        let advance_proj = |projector: &mut Projector, view: &Folded, at_ns: u64| -> PricingSnapshot {
            let clocks = Arc::new(view::market::MarketClocks::at(&view.market, view.cut_u64()));
            let slots: std::collections::BTreeSet<usize> = (0..view.market.cells().len()).collect();
            projector.observe(&slots, &clocks);
            projector
                .advance(
                    view,
                    Arc::clone(&funds),
                    clocks,
                    view::Stamp {
                        monotonic_ns: at_ns,
                        wall_ns: at_ns,
                    },
                )
                .unwrap()
        };

        // Build a 3-menu Scoped covering BTC (sequenced), QUIET (sequenced + printed), UNSEQ (unsequenced).
        let make_menu = |listing: &exact::name::Agreement, at_ns: u64| {
            let (mut s, _, _) = one_take(10);
            let mut m = s.menus.remove(0);
            m.at = view::Stamp {
                monotonic_ns: at_ns,
                wall_ns: at_ns,
            };
            let key = scoped_key(listing.id());
            let mut domain = (*m.domain).clone();
            domain.claims[0].origin = "coinbase".into();
            domain.claims[0].listing = key.clone();
            m.domain = Arc::new(domain);
            let mut alts: Vec<_> = m.alternatives.iter().cloned().collect();
            let leg = &mut alts[1].legs[0];
            leg.origin = "coinbase".into();
            leg.listing = key;
            leg.limit = ask.price.clone();
            leg.quantity = Q::one();
            m.alternatives = alts.into();
            m
        };
        let mut resting_leg = one_take(10).2;
        resting_leg.origin = "coinbase".into();
        resting_leg.listing = scoped_key(socket.quiet_listing.id());
        resting_leg.side = Side::Sell;
        resting_leg.limit = ask.price.clone();
        resting_leg.quantity = Q::one();
        resting_leg.mode = intake::admission::LimitMode::GTC;

        let mut maintained_idx = FillIndex::default();
        let assert_parity = |fills: &Fills,
                             ev: &FillEvidence,
                             snap: &PricingSnapshot,
                             scoped: &Scoped,
                             maintained_idx: &mut FillIndex,
                             at_ns: u64| {
            let (live_laws, live_ref) = fills
                .price_orders(snap, scoped, &snap.index, &mut FillIndex::default(), &routes, |_, _| true, |_, _| Vec::new())
                .unwrap();
            let (ev_maintained, ev_ref) = ev.price_all(scoped, maintained_idx).unwrap();
            let (ev_cold_idx, ev_cold_ref) = ev.price_all(scoped, &mut FillIndex::default()).unwrap();
            let fresh_ev = fills.evidence(&FillEvidence::default(), snap, &routes);
            let (fresh_laws, fresh_ref) = fresh_ev.price_all(scoped, &mut FillIndex::default()).unwrap();
            assert!((rows(&ev_maintained), &ev_ref) == (rows(&live_laws), &live_ref));
            assert!((rows(&ev_cold_idx), &ev_cold_ref) == (rows(&live_laws), &live_ref));
            assert!((rows(&fresh_laws), &fresh_ref) == (rows(&live_laws), &live_ref));
            assert_eq!(ev_maintained.law_count(), live_laws.law_count());
            let stamp = view::Stamp { monotonic_ns: at_ns, wall_ns: at_ns };
            let live_contact = fills.contact(snap, &resting_leg, stamp);
            let ev_contact = ev.contact(&resting_leg, stamp);
            assert_eq!(
                ev_contact.map(|c| (c.whole.to_bits(), c.any.to_bits())),
                live_contact.map(|c| (c.whole.to_bits(), c.any.to_bits()))
            );
        };

        // Cut 1: initial full FillEvidence + warm ColdTemplate.
        let t1 = t0 + 2 * SECOND;
        let snap1 = advance_proj(&mut projector, socket.fold.folded(), t1);
        let ev1 = fills.evidence(&FillEvidence::default(), &snap1, &routes);
        let mut scoped = one_take(10).0;
        scoped.menus = vec![
            make_menu(&socket.btc_listing, t1),
            make_menu(&socket.quiet_listing, t1),
            make_menu(&unseq_listing, t1),
        ];
        assert_parity(&fills, &ev1, &snap1, &scoped, &mut maintained_idx, t1);
        drop(snap1);
        assert!(projector.ready(), "FillEvidence must retain zero Projector Arcs");

        // Cut 2 (incremental + 4 s clock tick): BTC ticks on sequenced stream 1 (extending QUIET's
        // shared clock), UNSEQ-NOISY ticks on unsequenced stream 2 (must NOT move UNSEQ-USD), and
        // ColdTemplate refreshes cold IOC floors across the +4 s tick without rebuilding ladders.
        cut += 1;
        let t2 = t0 + 6 * SECOND;
        socket.update(cut, 6, 25);
        fills.market_change(&socket.change(&socket.btc_listing.clone(), cut, 6));
        cut += 1;
        let noisy_tr = Transition {
            cut,
            stamp: view::Stamp { monotonic_ns: t2, wall_ns: t2 },
            ops: vec![Op::Apply {
                event: Event::BookUpdates {
                    origin: "coinbase".into(),
                    stream_id: unseq_stream,
                    listing: unseq_other.clone(),
                    sequence: None,
                    updates: vec![LevelUpdate {
                        side: Side::Sell,
                        price: ask.price.clone(),
                        qty: Q::from_u64(3),
                        op: LevelOp::SetLevel,
                    }],
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        };
        socket.fold.folded_mut().apply_transition(&noisy_tr);
        fills.market_change(&Observed::Book {
            depth: &unseq_cell,
            slot: 0,
            listing: Arc::new(unseq_other),
            origin: "coinbase".into(),
            made: Made { receipt: cut, stream_id: unseq_stream, monotonic_ns: t2, wall_ns: t2 },
            top: Top { epoch: 0, held: true, ask: None, bid: None },
        });
        let snap2 = advance_proj(&mut projector, socket.fold.folded(), t2);
        let ev2 = fills.evidence(&ev1, &snap2, &routes);
        for m in &mut scoped.menus {
            m.at = view::Stamp { monotonic_ns: t2, wall_ns: t2 };
        }
        assert_parity(&fills, &ev2, &snap2, &scoped, &mut maintained_idx, t2);
        drop(snap2);
        assert!(projector.ready());

        // Cut 3 (adversarial socket-rep retirement + new print): remove BTC-USD's book (first rep
        // on sequenced stream 1) while QUIET-USD stays on stream 1 and receives a new print.
        cut += 1;
        let t3 = t0 + 10 * SECOND;
        let retire_btc = Transition {
            cut,
            stamp: view::Stamp { monotonic_ns: t3, wall_ns: t3 },
            ops: vec![Op::Apply {
                event: Event::LifecycleSignal {
                    origin: "coinbase".into(),
                    target: socket.btc_listing.clone(),
                    kind: view::LifecycleKind::Closed,
                    detail: "closed".into(),
                    effective_at: None,
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        };
        socket.fold.folded_mut().apply_transition(&retire_btc);
        fills.transition_books(socket.fold.folded(), &retire_btc);
        fills.print(
            "coinbase",
            scoped_key(socket.quiet_listing.id()),
            Some(Side::Buy),
            &ask.price,
            &Q::from_u64(7),
        );
        let snap3 = advance_proj(&mut projector, socket.fold.folded(), t3);
        let ev3 = fills.evidence(&ev2, &snap3, &routes);
        for m in &mut scoped.menus {
            m.at = view::Stamp { monotonic_ns: t3, wall_ns: t3 };
        }
        assert_parity(&fills, &ev3, &snap3, &scoped, &mut maintained_idx, t3);
        drop(snap3);
        assert!(projector.ready());

        // Cut 4 (adversarial depth withdrawal on cold IOC): drop UNSEQ-USD ask qty below leg.quantity
        // so ColdTemplate must invalidate (`levels_match == false`) and emit depth refusal.
        cut += 1;
        let t4 = t0 + 14 * SECOND;
        let thin_unseq = Transition {
            cut,
            stamp: view::Stamp { monotonic_ns: t4, wall_ns: t4 },
            ops: vec![Op::Apply {
                event: Event::BookSnapshot {
                    origin: "coinbase".into(),
                    stream_id: unseq_stream,
                    listing: unseq_listing.clone(),
                    extent: BookExtent::Full,
                    bids: vec![bid.clone()],
                    asks: vec![BookLevel {
                        price: ask.price.clone(),
                        qty: exact::num::Q::from_u64_ratio(
                            exact::num::Sign::Pos,
                            1,
                            exact::num::PosMag::from_u64(4).unwrap(),
                        ),
                    }],
                    sequence: None,
                },
                sequenced: false,
                sending_wall_ns: None,
            }],
        };
        socket.fold.folded_mut().apply_transition(&thin_unseq);
        fills.market_change(&Observed::Book {
            depth: &unseq_cell,
            slot: 0,
            listing: Arc::new(unseq_listing),
            origin: "coinbase".into(),
            made: Made { receipt: cut, stream_id: unseq_stream, monotonic_ns: t4, wall_ns: t4 },
            top: Top { epoch: 0, held: true, ask: None, bid: None },
        });
        let snap4 = advance_proj(&mut projector, socket.fold.folded(), t4);
        let ev4 = fills.evidence(&ev3, &snap4, &routes);
        for m in &mut scoped.menus {
            m.at = view::Stamp { monotonic_ns: t4, wall_ns: t4 };
        }
        assert_parity(&fills, &ev4, &snap4, &scoped, &mut maintained_idx, t4);
        drop(snap4);
        assert!(projector.ready());

        // Cut 5 (adversarial Activity::gap bulk invalidation): gap banks windows and bumps bulk_gen;
        // FillEvidence fails closed to full sync and matches live bit-for-bit.
        fills.market_change(&Socket::gap(2, 9, 12));
        let t5 = t0 + 18 * SECOND;
        let snap5 = advance_proj(&mut projector, socket.fold.folded(), t5);
        let ev5 = fills.evidence(&ev4, &snap5, &routes);
        for m in &mut scoped.menus {
            m.at = view::Stamp { monotonic_ns: t5, wall_ns: t5 };
        }
        assert_parity(&fills, &ev5, &snap5, &scoped, &mut maintained_idx, t5);
        drop(snap5);
        assert!(projector.ready());
    }

    #[test]
    fn quiet_book_on_unbroken_live_socket_without_local_delta_prices_cold_ioc_and_clears_on_gap() {
        let (mut scoped, _, leg) = one_take(10);
        let (_, listing, _, _, _, ask, bid) = eth_market();
        let t0 = 13_303_485_448_681u64;
        let t1 = t0 + 10_000_000_000;
        let t2 = t0 + 70_000_000_000;
        let sibling = exact::name::Agreement::of(exact::name::Scoped::of(
            b"kalshi market",
            b"SIBLING-ON-SAME-SOCKET",
        ));
        let make_view = |stream_id: u64, book_ns: u64| {
            let mut view = Folded::default();
            let stamp = view::Stamp { wall_ns: book_ns, monotonic_ns: book_ns };
            view.apply(
                1,
                stamp,
                &Event::BookSnapshot {
                    origin: leg.origin.clone(),
                    listing: listing.clone(),
                    stream_id,
                    extent: BookExtent::Full,
                    bids: vec![BookLevel {
                        price: bid.clone(),
                        qty: leg.quantity.clone(),
                    }],
                    asks: vec![BookLevel {
                        price: ask.clone(),
                        qty: leg.quantity.clone(),
                    }],
                    sequence: (stream_id != 0).then_some(1),
                },
            );
            view
        };
        let depth = CellRead {
            stream_id: 30,
            epoch: 0,
        };
        let sibling_change = |receipt: u64, ns: u64| Observed::Book {
            depth: &depth,
            slot: 99,
            listing: Arc::new(sibling.clone()),
            origin: leg.origin.as_str().into(),
            made: Made {
                receipt,
                stream_id: 30,
                monotonic_ns: ns,
                wall_ns: ns,
            },
            top: Top {
                epoch: 0,
                held: true,
                ask: None,
                bid: None,
            },
        };

        // Target book snapshot arrived at `t0` BEFORE `fills` attached mid-run (so `Markets::overlay`
        // emitted `Discontinuity { run: 1, from: 0, to: 100 }` and zero local deltas reached
        // `fills.activity`). Two sibling ticks on the same unbroken WS socket `(30, 0)` establish
        // continuous zero-change coverage `[t1, t2]` (`60 s`, `0` events).
        let view = make_view(30, t0);
        let name = (leg.origin.clone(), scoped_key(listing.id()));
        let mut fills = Fills::default();
        fills.market_change(&Observed::Discontinuity { run: 1, from: 0, to: 100 });
        fills.market_change(&sibling_change(2, t1));
        let routes = timings().before(3);
        let missing = "fill law: cold IOC missing latency or depletion rate";
        scoped.menus[0].at = view::Stamp { wall_ns: t1, monotonic_ns: t1 };
        let mut cache = FillIndex::default();
        // Zero-duration socket span (`through == resumed`) must still fail closed.
        let (laws0, refused0) = price(&fills, &view, &scoped, &routes, &mut cache);
        assert!(laws0.is_empty());
        assert_eq!(refused0.get(missing), Some(&1));

        // Second sibling tick advances unbroken socket clock to `t2` (`60 s` quiet span).
        fills.market_change(&sibling_change(3, t2));
        scoped.menus[0].at = view::Stamp { wall_ns: t2, monotonic_ns: t2 };
        let idx = BookIndex::at(&view);
        assert_eq!(fills.activity.span(&name, &idx), Some((0, t2 - t1)));
        let (laws_ok, refused_ok) = price(&fills, &view, &scoped, &routes, &mut cache);
        assert!(refused_ok.is_empty(), "quiet unbroken WS book must price cold IOC; refused={refused_ok:?}");
        assert_eq!(laws_ok.len(), 3, "expected marginal + favorable + adverse floors");

        // Adversarial control 1: streamless (`stream_id == 0`) book with no window MUST fail closed.
        let rest_view = make_view(0, t0);
        let (laws_rest, refused_rest) = price(&fills, &rest_view, &scoped, &routes, &mut cache);
        assert!(laws_rest.is_empty());
        assert_eq!(refused_rest.get(missing), Some(&1));

        // Adversarial control 2: direct SHM book published AFTER `sock.resumed` (`t1 + 5 s`) that
        // `activity` never observed MUST fail closed (never manufacture pre-publication quiet time).
        let ahead_view = make_view(30, t1 + 5_000_000_000);
        let (laws_ahead, refused_ahead) = price(&fills, &ahead_view, &scoped, &routes, &mut cache);
        assert!(laws_ahead.is_empty());
        assert_eq!(refused_ahead.get(missing), Some(&1));

        // Adversarial control 3: `Observed::Discontinuity` (`activity.gap()`) within run 1 clears
        // `sock.resumed` and immediately fails closed until post-gap continuity resumes.
        fills.market_change(&Observed::Discontinuity { run: 1, from: 3, to: 5 });
        let (laws_gap, refused_gap) = price(&fills, &view, &scoped, &routes, &mut cache);
        assert!(laws_gap.is_empty());
        assert_eq!(refused_gap.get(missing), Some(&1));

        // Adversarial control 4: a brand-new run starting at 0 with nothing skipped (`from == to`)
        // MUST keep unseen books unobserved even after sibling ticks establish `[resumed, through]`.
        fills.market_change(&Observed::Discontinuity { run: 2, from: 0, to: 0 });
        fills.market_change(&sibling_change(6, t2 + 10_000_000_000));
        fills.market_change(&sibling_change(7, t2 + 20_000_000_000));
        scoped.menus[0].at = view::Stamp {
            wall_ns: t2 + 20_000_000_000,
            monotonic_ns: t2 + 20_000_000_000,
        };
        let (laws_new_run, refused_new_run) = price(&fills, &view, &scoped, &routes, &mut cache);
        assert!(laws_new_run.is_empty());
        assert_eq!(refused_new_run.get(missing), Some(&1));
    }
}
