//! Real recorded requests and keeper outcomes. Book assignments and
//! intervening updates here are sensitivity controls, not historical prices.
use super::{decode, frame, mutate};
use exact::num::Q;
use exact::schema::Side;
use latent::factor::{Error, Integration, WorkingOrders};
use latent::{Latent, LatentState, Subject};
use serde_json::json;
use view::{Event, Stamp, View};

fn step(model: &Latent, state: &mut LatentState, v: &mut View, events: &[Event]) {
    let seq = v.cut_u64();
    let stamp = Stamp {
        wall_ns: 1_796_613_640_053_372_000 + seq,
        monotonic_ns: 1000 + seq,
    };
    v.advance(seq, stamp);
    for e in events {
        v.apply(seq, stamp, e);
    }
    model.step(state, v, stamp, None, events).unwrap();
}

#[test]
fn seven_legs_are_bound_to_their_own_books_and_stated_grade() {
    let model = Latent::new(11);
    let mut state = LatentState::new();
    let mut v = View::new();
    let request = decode(0, frame("comm_rfq_created.json", "ws/v2"));
    let Event::RfqSignal {
        origin,
        listing,
        rfq_id,
        details: Some(d),
        ..
    } = &request[0]
    else {
        panic!("request");
    };
    assert_eq!(d.legs.len(), 7);
    assert_eq!(d.allowed_leg_misses, Some(0));
    assert!(d.legs[1].yes_settlement_value == Some(Q::one()));
    let integration = Integration {
        pairs: 16,
        seed: 43,
    };
    step(&model, &mut state, &mut v, &request);
    assert!(matches!(
        state.price_request(&v, origin, rfq_id, integration),
        Err(Error::UnknownBook)
    ));
    let prices = assign_books(&model, &mut state, &mut v, d);
    step(&model, &mut state, &mut v, &request);
    let read = state
        .price_request(&v, origin, rfq_id, integration)
        .unwrap();
    assert_eq!((read.legs, read.fixed, read.book_seqs.len()), (7, 1, 6));
    let expected = prices.iter().product::<f64>();
    assert!((read.law.probability - expected).abs() < 1e-13);
    let at = v.last_stamp().unwrap();
    let price = |details: &view::RfqDetails| {
        state
            .market()
            .price(&v, origin, listing, details, at, integration)
    };
    let mut other = d.as_ref().clone();
    other.legs.reverse();
    assert_eq!(price(&other).unwrap().law, read.law);
    other.legs.reverse();
    other.legs[0].side = Some(Side::Sell);
    assert!(
        (price(&other).unwrap().law.probability - expected * (1.0 - prices[0]) / prices[0]).abs()
            < 1e-13
    );
    other.legs[1].side = Some(Side::Sell);
    assert_eq!(price(&other).unwrap().law.probability, 0.0);
    other.allowed_leg_misses = Some(1);
    assert!(price(&other).unwrap().law.probability > 0.0);
    other.allowed_leg_misses = None;
    assert!(matches!(price(&other), Err(Error::MissingRule)));
    other.allowed_leg_misses = Some(0);
    other.legs[1].yes_settlement_value = Some(intake::forecast::number("0.71").unwrap());
    assert!(matches!(price(&other), Err(Error::GradedLeg)));
    other.legs[1] = other.legs[0].clone();
    assert!(matches!(price(&other), Err(Error::DuplicateLeg)));
    other = d.as_ref().clone();
    other.legs[0].listing = None;
    assert!(matches!(price(&other), Err(Error::MissingSelection)));
    let mut learner = latent::factor::Filter::new(latent::factor::Window::default()).unwrap();
    let mut trade = decode(0, frame("trade_print.json", "ws/v2"))
        .into_iter()
        .find(|e| matches!(e, Event::TradePrint { .. }))
        .unwrap();
    let later = Stamp {
        monotonic_ns: at.monotonic_ns + 100,
        wall_ns: at.wall_ns + 100,
    };
    for (timestamp, expected) in [
        (None, Err(Error::MissingClock)),
        (Some(at.wall_ns + 15), Err(Error::Chronology)),
        (Some(at.wall_ns + 16), Ok(())),
    ] {
        if let Event::TradePrint {
            listing: parent,
            event_ts,
            sending_ts,
            ..
        } = &mut trade
        {
            *parent = listing.clone();
            *event_ts = timestamp.map(view::terms::utc_from_wall_ns);
            *sending_ts = Some(view::terms::utc_from_wall_ns(later.wall_ns));
        }
        assert_eq!(
            learner.observe_print(price(d).unwrap(), later, v.cut_u64(), &trade, 15),
            expected
        );
    }
    assert_eq!(learner.parameters().scores()[3].labels, 1);
    let mut private = request[0].clone();
    if let Event::RfqSignal {
        action,
        details: Some(meta),
        ..
    } = &mut private
    {
        *action = view::RfqAction::QuoteCreated;
        meta.subaccount = Some(99);
        meta.client_order_id = Some("not a public feature".into());
    }
    let before = state.universe().to_vec();
    step(&model, &mut state, &mut v, &[private]);
    assert!(state
        .subject(&Subject::Intervention(listing.clone()))
        .is_some());
    assert_eq!(state.universe(), before);
    let after = state
        .price_request(&v, origin, rfq_id, integration)
        .unwrap();
    assert_eq!(after.oldest_book_ns, read.oldest_book_ns);
    assert_eq!(after.law, read.law);
    v.retire_all_session_books();
    assert!(state
        .price_request(&v, origin, rfq_id, integration)
        .is_err());
}

fn assign_books(
    model: &Latent,
    state: &mut LatentState,
    v: &mut View,
    d: &view::RfqDetails,
) -> Vec<f64> {
    let book = frame("orderbook_snapshot_populated.json", "ws/v2");
    let mut prices = vec![];
    for (i, leg) in d.legs.iter().enumerate() {
        if leg.yes_settlement_value.is_some() {
            continue;
        }
        let bid = 20 + i * 5;
        // The test emits the default (NO-price) wire convention, unlike
        // the archived use_yes_price=true template. Verify decoded YES asks.
        let record = mutate(&book, |v| {
            v["msg"]["market_ticker"] = json!(leg.market_id);
            v["msg"]["yes_dollars_fp"] = json!([[format!("0.{bid:02}00"), "12.00"]]);
            v["msg"]["no_dollars_fp"] = json!([[format!("0.{:02}00", 100 - bid - 2), "10.00"]]);
        });
        let events = decode(0, record);
        let Event::BookSnapshot { asks, .. } = &events[0] else {
            panic!("book");
        };
        let expected_ask = intake::forecast::number(&format!("0.{:02}", bid + 2)).unwrap();
        assert!(asks[0].price == expected_ask);
        step(model, state, v, &events);
        prices.push(f64::from(u32::try_from(bid + 1).unwrap()) / 100.0);
    }
    prices
}

#[test]
fn shared_measurements_bind_by_scoped_source_and_apply_only_at_receipt() {
    use latent::factor::{Binding, Source, Window};
    let request = decode(0, frame("comm_rfq_created.json", "ws/v2"));
    let Event::RfqSignal {
        origin,
        listing,
        rfq_id,
        details: Some(d),
        ..
    } = &request[0]
    else {
        panic!("request");
    };
    let tick = decode(0, frame("cfbenchmarks_5hz.json", "ws/v2"));
    let Event::StreamTick {
        party,
        quantity,
        stream_label,
        ..
    } = &tick[0]
    else {
        panic!("measurement");
    };
    // Counterfactual exposure control only. These sports contracts are not
    // claimed to depend on the recorded DOGE benchmark.
    let source = Source {
        publisher: view::scoped_key(party.id()),
        quantity: view::scoped_key(quantity.id()),
        stream: stream_label.clone(),
    };
    let mut state = LatentState::with_window(Window {
        bucket_ns: 1,
        lookback_ns: 100,
        max_age_ns: 100,
    })
    .unwrap();
    for i in [0, 2] {
        state
            .bind_driver(Binding {
                origin: origin.clone(),
                listing: (
                    listing.id().registry().to_vec(),
                    d.legs[i].market_id.as_bytes().to_vec(),
                ),
                source: source.clone(),
                increasing: i == 0,
            })
            .unwrap();
    }
    let mut v = View::new();
    let model = Latent::new(42);
    let rule = Integration {
        pairs: 512,
        seed: 0,
    };
    assign_books(&model, &mut state, &mut v, d);
    step(&model, &mut state, &mut v, &request);
    assert!(matches!(
        state.price_request(&v, origin, rfq_id, rule),
        Err(Error::MissingDriver)
    ));
    step(&model, &mut state, &mut v, &tick);
    let before = state.price_request(&v, origin, rfq_id, rule).unwrap();
    assert_eq!(before.law.shared_factors, 0);
    let mut changed = tick.clone();
    if let Event::StreamTick {
        value, valid_at, ..
    } = &mut changed[0]
    {
        *value = intake::forecast::number("0.0496").unwrap();
        *valid_at = Some(view::terms::utc_from_wall_ns(1_796_613_640_001_000_000));
    }
    step(&model, &mut state, &mut v, &changed);
    step(&model, &mut state, &mut v, &tick);
    let after = state.price_request(&v, origin, rfq_id, rule).unwrap();
    assert_eq!(state.market().driver_counts(), (2, 1));
    assert_eq!(after.law.shared_factors, 1);
    assert_eq!(after.source_seqs, [before.issued_seq + 1]);
    assert!(after.law.probability < after.law.independent);
    assert_eq!(
        state.price_request(&v, origin, rfq_id, rule).unwrap().law,
        after.law
    );
}

#[test]
fn a_common_source_is_one_draw_without_any_component_book() {
    use latent::factor::{surface::Region, Binding, Fixing, ProjectionBook, Source, Window};
    // Recorded seven-leg wire, grade and orientations; the assignment to a
    // common CF measurement and second tick are sensitivity interventions,
    // NOT evidence that any sports leg settles on this cryptocurrency.
    let request = decode(0, frame("comm_rfq_created.json", "ws/v2"));
    let Event::RfqSignal {
        origin,
        listing,
        details: Some(d),
        ..
    } = &request[0]
    else {
        panic!("request")
    };
    let tick = decode(0, frame("cfbenchmarks_5hz.json", "ws/v2"));
    let Event::StreamTick {
        party,
        quantity,
        stream_label,
        ..
    } = &tick[0]
    else {
        panic!("source")
    };
    let source = Source {
        publisher: view::scoped_key(party.id()),
        quantity: view::scoped_key(quantity.id()),
        stream: stream_label.clone(),
    };
    let mut state = LatentState::with_window(Window {
        bucket_ns: 1,
        lookback_ns: 2,
        max_age_ns: 10,
    })
    .unwrap();
    let t = 1_796_613_640_053_372_000;
    let mut index = ProjectionBook::default();
    for leg in &d.legs {
        if leg.yes_settlement_value.is_some() {
            continue;
        }
        let key = view::scoped_key(leg.listing.as_ref().unwrap().id());
        state
            .bind_driver(Binding {
                origin: origin.clone(),
                listing: key.clone(),
                increasing: true,
                source: source.clone(),
            })
            .unwrap();
        index
            .bind(
                origin.clone(),
                key,
                Fixing {
                    measurement: source.clone(),
                    sample_ns: vec![t + 10],
                },
                Region {
                    lower: Some(0.0496),
                    upper: None,
                    inside: leg.side == Some(Side::Buy),
                },
                t - 1,
            )
            .unwrap();
    }
    let mut v = View::new();
    let model = Latent::new(13);
    let rule = Integration { pairs: 8, seed: 1 };
    step(&model, &mut state, &mut v, &tick);
    let mut second = tick.clone();
    if let Event::StreamTick {
        valid_at, value, ..
    } = &mut second[0]
    {
        *valid_at = Some(view::terms::utc_from_wall_ns(t));
        *value = intake::forecast::number("0.0496").unwrap();
    }
    step(&model, &mut state, &mut v, &second);
    step(&model, &mut state, &mut v, &request);
    assert!(v.books().is_empty());
    let price = |details: &view::RfqDetails, index: &ProjectionBook| {
        state
            .market()
            .price_from_sources(&v, origin, listing, details, index, rule)
    };
    assert!(matches!(
        price(d, &ProjectionBook::default()),
        Err(Error::MissingDriver)
    ));
    let q = price(d, &index).unwrap();
    assert_eq!(q.fixings, 1);
    assert_eq!(q.source_seqs, [0, 1]);
    assert!((q.probability - 0.5).abs() < 1e-12);
    let mut reversed = d.as_ref().clone();
    reversed.legs.reverse();
    assert_eq!(price(&reversed, &index).unwrap().probability, q.probability);
    reversed.legs.last_mut().unwrap().side = Some(Side::Sell);
    assert_eq!(price(&reversed, &index).unwrap().probability, 0.0);
    reversed.allowed_leg_misses = Some(1);
    assert!((price(&reversed, &index).unwrap().probability - 0.5).abs() < 1e-12);
}

#[test]
fn executed_and_partially_filled_cancellation_teach_different_outcomes_once() {
    let orders = decode(
        0,
        frame("account/rest_portfolio_orders.json", "rest/orders"),
    );
    let mut learner = WorkingOrders::default();
    for event in &orders {
        let Event::OrderState { terminal: true, .. } = event else {
            continue;
        };
        let mut action = event.clone();
        if let Event::OrderState {
            terminal,
            filled,
            status,
            ..
        } = &mut action
        {
            *terminal = false;
            *filled = Some(Q::zero());
            *status = "resting".into();
        }
        learner.observe(0, &action).unwrap();
    }
    assert_eq!(learner.open(), 2);
    assert_eq!(learner.model().scores().0.labels, 0);
    for seq in [1, 2] {
        for event in &orders {
            learner.observe(seq, event).unwrap();
        }
    }
    assert_eq!(learner.open(), 0);
    let (any, full) = learner.model().scores();
    assert_eq!((any.labels, full.labels), (2, 2));
    assert!((any.squared_error - 0.5).abs() < 1e-14 && (full.squared_error - 0.5).abs() < 1e-14);
    assert_ne!(learner.model().parameters().next(), Some(0.0));
    assert_eq!(learner.unpaired, 2);
    // A prior must change the next read exactly as the fitted model does,
    // without importing its evidence, and cannot be used before availability.
    use latent::factor::{Action, Execution, Filter, Window};
    let first = orders
        .iter()
        .find_map(|e| {
            if let Event::OrderState {
                intent, limit, qty, ..
            } = e
            {
                Some(Action {
                    intent: *intent,
                    limit: limit.clone(),
                    quantity: qty.clone(),
                    touch: None,
                })
            } else {
                None
            }
        })
        .unwrap();
    let mut saved: Vec<_> = learner.model().parameters().map(f64::to_bits).collect();
    let public: Vec<_> = Filter::new(Window::default())
        .unwrap()
        .parameters()
        .values()
        .map(f64::to_bits)
        .collect();
    let state = LatentState::warm(Window::default(), 4, &public, &saved).unwrap();
    let prior = state.working_orders().model();
    assert!(matches!(prior.issue(3, &first), Err(Error::Chronology)));
    assert_eq!(
        prior.issue(4, &first).unwrap().probabilities(),
        learner.model().issue(4, &first).unwrap().probabilities()
    );
    assert_eq!(prior.scores().0.labels, 0);
    assert!(Execution::warm(4, &public).is_err());
    assert!(Filter::warm(Window::default(), 4, &saved).is_err());
    // Measured quantity and intent from one archived execution. A delayed
    // settlement may teach only the marked head, never the earlier ticket.
    let mut conditional = latent::factor::ResponseModel::new(2).unwrap();
    let probabilities = [0.3, 0.7];
    assert!(conditional.issue(3, &first, &[0.5, 0.7]).is_err());
    let issued = conditional.issue(3, &first, &probabilities).unwrap();
    assert_eq!(issued.joint(), issued.independent());
    let early = conditional.issue(3, &first, &probabilities).unwrap();
    assert!(matches!(
        conditional.terminate(early, 3, &first.quantity),
        Err(Error::Chronology)
    ));
    let marked = conditional.terminate(issued, 4, &first.quantity).unwrap();
    assert!(matches!(
        conditional.issue(4, &first, &probabilities),
        Err(Error::Chronology)
    ));
    let pre = conditional.issue(5, &first, &probabilities).unwrap();
    conditional.settle(marked, 6, 1).unwrap();
    assert!(matches!(
        conditional.issue(6, &first, &probabilities),
        Err(Error::Chronology)
    ));
    let post = conditional.issue(7, &first, &probabilities).unwrap();
    assert_eq!(post.independent(), pre.independent());
    assert_eq!(post.joint()[0], pre.joint()[0]);
    assert_ne!(post.joint()[1], pre.joint()[1]);
    for (row, p) in post.joint().iter().zip(probabilities) {
        assert!((row.iter().sum::<f64>() - p).abs() < 1e-14);
    }
    saved[0] = f64::NAN.to_bits();
    assert!(Execution::warm(4, &saved).is_err());
}
