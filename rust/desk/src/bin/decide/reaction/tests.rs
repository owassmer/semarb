use super::*;
use desk::hot_path::{Authorization, Region};
use exact::{
    name::{Agreement, Asset, Party, Quantity, Scoped},
    num::{PosQ, Q},
    schema::{BookExtent, BookLevel},
    unit::{Denominator, Dimension, UnitSpec},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::thread;
use std::time::{Duration, Instant};
use tape::{
    shm::{
        cells::{CellBook, Cells, SeriesValue},
        changes::{Change, Made},
    },
    submission::{Incoming, PendingSubmission, Progress, Submissions, Submitter},
};
use view::{
    Act, DecisionRef, Event, GuardSource, Market, OrderIntent, OriginState, QuoteGuard, Stamp,
};

fn receive(mut incoming: Incoming) -> PendingSubmission {
    let start = Instant::now();
    loop {
        assert!(start.elapsed() < Duration::from_secs(10));
        match incoming.advance().unwrap() {
            Progress::Complete(result) => return result,
            Progress::Partial(next) => incoming = next,
        }
        thread::yield_now();
    }
}

#[test]
fn recorded_crossing_reaches_the_order_socket_with_the_priced_guard_and_ioc_depth() {
    exercise_crossing(false, false, None);
}

#[test]
fn a_take_across_two_levels_fires_on_the_publication_restoring_the_second_level() {
    exercise_crossing(true, false, None);
}

#[test]
fn a_passive_price_enters_on_the_recorded_signal_with_its_book_guard() {
    exercise_crossing(false, true, None);
}

#[test]
fn one_publication_can_use_two_prepared_sockets_before_the_first_reply() {
    exercise_crossing(false, false, Some(1));
}

#[test]
fn a_ready_leg_waits_for_the_other_leg_and_both_use_the_earliest_expiry() {
    exercise_crossing(false, false, Some(0));
}

#[test]
fn refused_listing_does_not_suppress_an_independent_crossing() {
    run_crossing(false, false, Some(1), true);
}

fn exercise_crossing(sweep: bool, passive: bool, peer_column: Option<u64>) {
    run_crossing(sweep, passive, peer_column, false);
}

fn run_crossing(sweep: bool, passive: bool, peer_column: Option<u64>, refuse_peer: bool) {
    let csv =
        include_str!("../../../../../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv");
    let ticks: Vec<_> = csv
        .lines()
        .filter(|line| line.as_bytes().first().is_some_and(u8::is_ascii_digit))
        .take(3)
        .map(|line| {
            let mut fields = line.split(',');
            let ns = fields.next().unwrap().parse::<u64>().unwrap() * 1_000_000;
            (
                ns,
                intake::forecast::number(fields.next().unwrap()).unwrap(),
            )
        })
        .collect();
    let recorded = include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    );
    let frame: Value = serde_json::from_slice(recorded).unwrap();
    let msg = &frame["payload"]["msg"];
    let origin = frame["origin"].as_str().unwrap();
    let listing = Agreement::of(Scoped::of(
        origin.as_bytes(),
        msg["market_ticker"].as_str().unwrap().as_bytes(),
    ));
    let named = |list: &str| -> Vec<BookLevel> {
        msg[list]
            .as_array()
            .unwrap()
            .iter()
            .map(|pair| BookLevel {
                price: intake::forecast::number(pair[0].as_str().unwrap()).unwrap(),
                qty: intake::forecast::number(pair[1].as_str().unwrap()).unwrap(),
            })
            .collect()
    };
    let book_event = Event::BookSnapshot {
        origin: origin.into(),
        stream_id: 7,
        listing: listing.clone(),
        extent: BookExtent::Full,
        bids: named("yes_dollars_fp"),
        asks: named("no_dollars_fp"),
        sequence: frame["payload"]["seq"].as_u64(),
    };
    let start = clock::now().monotonic_ns;
    let dir = std::env::temp_dir().join(format!("react-{}-{start}", std::process::id()));
    let socket = Submissions::bind(&dir).unwrap();
    let ring = dir.join("tape.ring");
    let writer = Cells::create(&ring.with_extension("cells"), start).unwrap();
    let mut market = Market::default();
    let state = |_: &str| OriginState {
        epoch: 0,
        in_maintenance: false,
    };
    let quiet = 5_000_000_000u64;
    let stamp = Stamp {
        wall_ns: frame["payload"]["sending_ts_ms"].as_u64().unwrap() * 1_000_000,
        monotonic_ns: start - quiet,
    };
    market.apply_delivery(1, stamp, &book_event, false, None, state);
    // A second listing on the same stream advances continuity without
    // changing the book we intend to trade.
    let sibling: Value = serde_json::from_slice(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot.json"
    ))
    .unwrap();
    let sibling = Event::BookSnapshot {
        origin: origin.into(),
        stream_id: 7,
        listing: Agreement::of(Scoped::of(
            origin.as_bytes(),
            sibling["payload"]["msg"]["market_ticker"]
                .as_str()
                .unwrap()
                .as_bytes(),
        )),
        extent: BookExtent::Full,
        bids: Vec::new(),
        asks: Vec::new(),
        sequence: sibling["payload"]["seq"].as_u64(),
    };
    let book = market.book(origin, &listing).unwrap();
    let (bp, bq, bids) = book.bids.units().unwrap();
    let (ap, aq, asks) = book.asks.units().unwrap();
    let slot = writer
        .slot(origin, listing.id().registry(), listing.id().code())
        .unwrap();
    let bids: Vec<_> = bids.collect();
    let asks: Vec<_> = asks.collect();
    let image = CellBook {
        book_sequence: book.last_sequence.unwrap(),
        receipt: book.cut,
        epoch: book.epoch,
        wall_ns: stamp.wall_ns,
        monotonic_ns: stamp.monotonic_ns,
        stream_id: book.stream_id,
        bid_scales: (bp, bq),
        ask_scales: (ap, aq),
        flags: 0,
        bids: &bids,
        asks: &asks,
    };
    writer.write(slot, &image).unwrap();
    let publish_depth = |receipt, count| {
        let monotonic_ns = clock::now().monotonic_ns;
        let update = CellBook {
            book_sequence: image.book_sequence + receipt,
            receipt,
            monotonic_ns,
            wall_ns: stamp.wall_ns + receipt,
            asks: &asks[..count],
            ..image
        };
        let cell_seq = writer.write(slot, &update).unwrap();
        writer.changes().publish_book(
            Made {
                receipt,
                stream_id: image.stream_id,
                wall_ns: update.wall_ns,
                monotonic_ns,
            },
            slot, cell_seq, &update,
        ).unwrap();
    };
    let top = book.asks.first().unwrap();
    let (limit, size) = if passive {
        let bid = book.bids.first().unwrap();
        (
            bid.price.add(&intake::forecast::number("0.001").unwrap()),
            bid.qty,
        )
    } else if sweep {
        let next = book.asks.iter().nth(1).unwrap();
        (next.price, top.qty.add(&next.qty))
    } else {
        (top.price, top.qty)
    };
    let depth = GuardSource::Book {
        origin: origin.into(),
        listing: listing.clone(),
    };
    let party = Party::of(Scoped::of(b"publisher", b"cf benchmarks"));
    let quantity = Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI"));
    let stream = GuardSource::Stream {
        party: party.clone(),
        quantity: quantity.clone(),
    };
    let unit = UnitSpec::of(
        Dimension::Asset {
            asset: Asset::of(Scoped::of(b"asset", b"USD")),
        },
        Denominator::One,
        PosQ::one(),
    );
    let mut bytes = Vec::new();
    unit.encode(&mut bytes);
    let series = writer
        .series(
            (party.id().registry(), party.id().code()),
            (quantity.id().registry(), quantity.id().code()),
            b"BRTI",
            &bytes,
        )
        .unwrap();
    let publish = |i: usize| {
        let (ns, value) = &ticks[i];
        let (value, scale) = view::decimal_units(value).unwrap();
        let receipt = u64::try_from(i).unwrap() + 2 + u64::from(sweep && i == 2);
        let monotonic_ns = clock::now().monotonic_ns;
        let cell_seq = writer.write_series(
            series,
            &SeriesValue {
                receipt,
                wall_ns: *ns,
                monotonic_ns,
                stream_id: 9,
                valid_ns: *ns,
                value,
                scale,
                ..SeriesValue::default()
            },
        );
        writer
            .changes()
            .publish(
                Made {
                    receipt,
                    stream_id: 9,
                    wall_ns: *ns,
                    monotonic_ns,
                },
                &[Change::Series {
                    slot: series,
                    cell_seq,
                    value: tape::shm::changes::Value {
                        units: value,
                        scale,
                        flags: 0,
                        valid_ns: *ns,
                    },
                }],
            )
            .unwrap();
    };
    publish(0);
    let mut source = intake::markets::Markets::open_oldest(&ring).unwrap();
    let mut head = desk::outcome::observation::Head::new(&desk::outcome::credal::total_risk());
    head.overlay(&mut market, &mut source, |_| {}).unwrap();
    let later = Stamp {
        monotonic_ns: start,
        wall_ns: stamp.wall_ns + quiet,
    };
    market.apply_delivery(2, later, &sibling, false, None, state);
    assert!(Handle::start(&dir, &ring, start ^ 1).is_err());
    let mut handle = Handle::start(&dir, &ring, start).unwrap();
    let mut snapshot = handle.snapshot(&ring).unwrap();
    let version = Sha256::digest(recorded).into();
    let age = if passive { 5_000_000_000u64 } else { 2_000_000_000u64 };
    assert!(stamp.monotonic_ns + age <= start);
    // The market writer has already published receipt 2 while the ledger
    // decision covers [0, 2). Both source clocks must survive exercise.
    let priced = desk::outcome::menu::Scoped {
        cut: 2,
        chain: Sha256::digest(csv.as_bytes()).into(),
        menus: Vec::new(),
        refusals: Default::default(),
        timing: Default::default(),
    };
    let measure = QuoteGuard {
        source: stream.clone(),
        low: Some(Q::from_u64(47210)),
        high: None,
    };
    use crate::{MakerTouch, Side};
    use intake::guards::book_breached;
    let external = MakerTouch::at(&market, origin, &listing).unwrap();
    let touch = external
        .guard(origin, listing.clone(), Side::Buy, &limit)
        .unwrap();
    if passive {
        let bid = external.own(Side::Buy).unwrap();
        let ask = external.own(Side::Sell).unwrap();
        let tick = intake::forecast::number("0.001").unwrap();
        let sell = external
            .guard(origin, listing.clone(), Side::Sell, &ask.sub(&tick))
            .unwrap();
        assert!(touch.low.as_ref() == Some(bid));
        assert!(sell.high.as_ref() == Some(ask));
        assert!(!book_breached(&touch, Some(bid), Some(ask)));
        assert!(!book_breached(&sell, Some(bid), Some(ask)));
        assert!(book_breached(&touch, Some(&bid.sub(&tick)), Some(ask)));
        assert!(book_breached(&sell, Some(bid), Some(&ask.add(&tick))));
        assert!(book_breached(&touch, None, Some(ask)));
        assert!(book_breached(&sell, Some(bid), None));
    }
    let mut economic = crate::EconomicState::default();
    let mut folding = crate::Folding::default();
    let book_key = (origin.to_owned(), view::scoped_key(listing.id()));
    let stream_key = (
        view::scoped_key(party.id()),
        view::scoped_key(quantity.id()),
    );
    let (books, changed) = freeze(&mut folding, &mut market, priced.cut);
    let mut delta = desk::outcome::menu::MenuDelta::default();
    delta.revision = 1;
    let mut touches = {
        let names = names(&market);
        economic.inputs.begin(|slot| names.get(slot)?.as_ref(), &delta, 0)
    };
    let Event::BookSnapshot { listing: sibling_id, .. } = &sibling else { panic!() };
    let peer_key = (origin.to_owned(), view::scoped_key(sibling_id.id()));
    for key in [&book_key, &peer_key] {
        economic.inputs.check((&key.0, &key.1), &books, false, true, false, |observed| {
            assert_eq!(observed, Some(later.monotonic_ns));
            Ok(0)
        }).unwrap();
    }
    assert_eq!(economic.inputs.reads, 1);
    let (bid, ask) = books.touch(&book_key).unwrap();
    assert!(bid == &external.bid);
    assert!(ask == &external.ask);
    Arc::get_mut(&mut touches)
        .unwrap()
        .entry(book_key.0.clone())
        .or_default()
        .insert(book_key.1.clone(), external);
    economic.inputs.finish(&touches);
    drop(touches);
    let clocks = books.clocks.clone();
    drop(books);
    snapshot
        .refresh(&market, &mut source, &clocks, &changed)
        .unwrap();
    snapshot.freeze(&priced, version, clocks).unwrap();
    assert_eq!(
        snapshot.clocks.observed(&book_key).unwrap(),
        later.monotonic_ns
    );
    let rebuilt = view::market::MarketClocks::at(&market, priced.cut);
    assert_eq!(
        snapshot.clocks.observed(&book_key),
        rebuilt.observed(&book_key)
    );
    assert_eq!(
        snapshot.clocks.stream(&stream_key),
        rebuilt.stream(&stream_key)
    );
    let priced_market = market.clone();
    let mut publication = snapshot.publication();
    // A new benchmark update enters the strategic view during the solve.
    // The answer still binds the first tick and exercises on the third.
    if sweep {
        publish(1);
        head.overlay(&mut market, &mut source, |_| {}).unwrap();
        assert_eq!(source.revision(series).unwrap().0, 4);
        let (next, changes) = freeze(&mut folding, &mut market, priced.cut);
        assert!(next.clocks.changed_series().contains(&stream_key));
        snapshot.advance(&market, &mut source, &next.clocks, &changes).unwrap();
        assert_ne!(next.clocks.stream(&stream_key), snapshot.clocks.stream(&stream_key));
    }
    assert!(snapshot.priced(&stream, 3, version, age).is_err());
    let inputs = [&stream, &depth].map(|s| snapshot.priced(s, 2, version, age).unwrap());
    assert_eq!(inputs[0].sequence, 2);
    assert_eq!(inputs[0].publication.cut, 3);
    let mut conflict = measurement(&market, &party, &quantity).unwrap().clone();
    conflict.stream_label.push_str("-alternate");
    market.tick(
        (
            view::scoped_key(party.id()),
            view::scoped_key(quantity.id()),
            conflict.stream_label.clone(),
        ),
        conflict,
    );
    assert!(measurement(&market, &party, &quantity).is_err());
    let order = OrderRequest {
        origin: origin.into(),
        account: None,
        client_order_id: msg["market_id"].as_str().unwrap().into(),
        act: Act::Enter {
            listing,
            intent: OrderIntent::BuyLong,
            limit,
            quantity: size,
            immediate: !passive,
            post_only: passive,
        },
        deadline_monotonic_ns: start + age,
        decision: Some(DecisionRef {
            cut: 2,
            menu: version,
            alternative: 0,
            chain: priced.chain,
        }),
        guards: if passive {
            vec![measure, touch]
        } else {
            vec![measure]
        },
        contingent: None,
        semantic: None,
    };
    let mut wrong = order.clone();
    wrong.decision.as_mut().unwrap().chain[0] ^= 1;
    assert!(Plan::prepare(&mut snapshot, &[wrong], &inputs, &mut source).is_err());
    let mut wrong = order.clone();
    wrong.decision.as_mut().unwrap().cut = 3;
    assert!(Plan::prepare(&mut snapshot, &[wrong], &inputs, &mut source).is_err());
    let mut wrong = order.clone();
    wrong.decision.as_mut().unwrap().menu[0] ^= 1;
    assert!(Plan::prepare(&mut snapshot, &[wrong], &inputs, &mut source).is_err());
    let mut orders = vec![order.clone()];
    if let Some(column) = peer_column {
        let mut peer = order.clone();
        peer.client_order_id.push_str("-second");
        peer.decision.as_mut().unwrap().alternative = column;
        if column == 0 {
            peer.guards.clear();
            peer.deadline_monotonic_ns -= 1;
        }
        orders.push(peer);
    }
    let (next, changed) = freeze(&mut folding, &mut market, priced.cut);
    snapshot.advance(&market, &mut source, &next.clocks, &changed).unwrap();
    assert!(next.clocks.stream(&stream_key).is_none());
    let stale = next.clocks.clone();
    drop(next);
    let mut made = crate::Made {
        clocks: stale,
        plan: None,
        requests: orders.clone(),
        record: json!({
            "evidence": {"market": {"monotonic_ns": clock::now().monotonic_ns}},
            "authorizations": vec![Value::Null; orders.len()]
        }),
        equity: Default::default(),
        at_ns: Q::zero(),
        timing: Value::Null,
    };
    assert_eq!(made.clocks.cut, snapshot.clocks.cut);
    assert_ne!(made.clocks.revision, snapshot.clocks.revision);
    assert!(crate::conditional::prepare(&mut made, &mut source, &mut snapshot).is_err());
    made.clocks = snapshot.clocks.clone();
    let mut independent = intake::markets::Markets::open(&ring).unwrap();
    crate::conditional::prepare(&mut made, &mut independent, &mut publication).unwrap();
    drop(publication);
    let plan = made.plan.take().unwrap();
    let live_record = made.record.clone();
    made.requests.clone_from(&orders);
    made.record["authorizations"] = json!(vec![Value::Null; orders.len()]);
    crate::conditional::replay(&mut made, &priced_market, &live_record["market_cells"]).unwrap();
    assert_eq!(made.record, live_record);
    made.record["evidence"]["market"]["monotonic_ns"] = json!(start - 1);
    assert!(
        crate::conditional::replay(&mut made, &priced_market, &live_record["market_cells"])
            .is_err()
    );
    let grant = plan.authorizations()[0].clone();
    // A tick between pricing and WAL acknowledgement must be included at activation.
    if sweep {
        publish_depth(4, 1);
    } else if !passive {
        publish(1);
    }
    let owner = intake::execution::PolicyOwner { tape: [1; 32], epoch: 0, run: start };
    let binding = intake::execution::PolicyBinding::successor(&owner, None, [8; 32]).unwrap();
    let mut committed = intake::execution::IssuanceReceipt { seq: 1, policy: Some(binding.policy), digest: [8; 32] };
    assert!(handle.recorded(2, &committed).is_err());
    committed.seq = 8;
    let publication = handle.recorded(2, &committed).unwrap();
    assert!(handle.recorded(2, &committed).is_err());
    let mut ack = intake::execution::GrantReady {
        binding,
        seq: 8,
        through: 9,
        orders: u64::try_from(orders.len()).unwrap(),
        ready: orders
            .iter()
            .map(|order| order.client_order_id.clone())
            .collect(),
        failed: BTreeMap::new(),
    };
    let mut wrong = ack.clone();
    wrong.binding.policy.digest[0] ^= 1;
    assert!(handle.arm(publication, &orders, Some(&plan), wrong, vec![], &Submitter::new(&dir)).is_err());
    let mut fork = ack.clone();
    fork.binding = intake::execution::PolicyBinding::successor(&owner, Some(ack.binding.policy), [8; 32]).unwrap();
    fork.binding.verify([8; 32]).unwrap();
    assert!(handle.arm(publication, &orders, Some(&plan), fork, vec![], &Submitter::new(&dir)).is_err());
    let mut foreign = owner.clone();
    foreign.run ^= 1;
    let mut other = ack.clone();
    other.binding = intake::execution::PolicyBinding::successor(&foreign, None, [8; 32]).unwrap();
    assert!(handle.arm(publication, &orders, Some(&plan), other, vec![], &Submitter::new(&dir)).is_err());
    assert!(custody::membership(2, 9, &orders, &ack).is_err());
    let mut stale = ack.clone();
    stale.through = stale.seq;
    assert!(custody::membership(2, 8, &orders, &stale).is_err());
    if peer_column == Some(0) || refuse_peer {
        let mut partial = ack.clone();
        partial
            .failed
            .insert(partial.ready.pop().unwrap(), "listing withdrawn".into());
        if refuse_peer {
            ack = partial;
        } else {
            assert!(custody::membership(2, 8, &orders, &partial).is_err());
        }
    }
    let mut activations = super::replay::Activations::default();
    let mut cursor = intake::execution::PolicyCursor::new(owner.clone());
    let frame = ack.activation().unwrap();
    assert!(activations.accept(&frame, 10).is_err());
    activations.stage(&cursor, 8, committed.digest).unwrap();
    assert!(activations.accept(&frame, 8).is_err());
    activations.clear();
    assert!(activations.accept(&frame, 10).is_err());
    activations.stage(&cursor, 8, committed.digest).unwrap();
    cursor.commit(8, committed.digest, false).unwrap();
    cursor.commit(9, [9; 32], true).unwrap();
    for payload in [json!({"body": {}}), json!({"decision":{"cut":2},"cancel_client_order_id":"prior"})] {
        let mut stale = super::replay::Activations::default();
        stale.stage(&intake::execution::PolicyCursor::new(owner.clone()), 8, committed.digest).unwrap();
        stale.intent("kalshi", ack.through, &serde_json::to_vec(&payload).unwrap()).unwrap();
        assert!(stale.accept(&frame, 10).is_err());
    }
    // Scoped activation: a disjoint-origin intent at ack.through must NOT fence kalshi, while
    // a same-origin kalshi intent at ack.through MUST fence it.
    {
        let k_cursor = intake::execution::PolicyCursor::for_scope(owner.clone(), "kalshi");
        let k_binding = intake::execution::PolicyBinding::successor_for_scope(
            &owner,
            "kalshi",
            None,
            committed.digest,
        )
        .unwrap();
        let k_ack = intake::execution::GrantReady { binding: k_binding, ..ack.clone() };
        let k_frame = k_ack.activation().unwrap();
        let mut disjoint = super::replay::Activations::default();
        disjoint.stage(&k_cursor, 8, committed.digest).unwrap();
        disjoint
            .intent("polymarket-us", k_ack.through, &serde_json::to_vec(&json!({"body": {}})).unwrap())
            .unwrap();
        disjoint.accept(&k_frame, 10).expect("disjoint origin intent must not fence kalshi");
        let mut same = super::replay::Activations::default();
        same.stage(&k_cursor, 8, committed.digest).unwrap();
        same.intent("kalshi", k_ack.through, &serde_json::to_vec(&json!({"body": {}})).unwrap())
            .unwrap();
        assert!(same.accept(&k_frame, 10).is_err(), "same origin intent must fence kalshi");
    }
    for payload in [json!({"guard_cancel":true}), json!({"decision":null,"cancel_client_order_id":"prior"}),
        json!({"cancel_order_ids":["prior"]})] {
        activations.intent("kalshi", ack.through, &serde_json::to_vec(&payload).unwrap()).unwrap();
    }
    activations.accept(&frame, 10).unwrap();
    assert!(activations.accept(&frame, 11).is_err());
    activations.verify(2, 8, &orders).unwrap();
    assert!(activations.verify(2, 8, &orders[1..]).is_err());
    activations.stage(&cursor, 11, [11; 32]).unwrap();
    assert!(activations.accept(&frame, 12).is_err());
    let lane = Submissions::bind_decisions(&dir).unwrap();
    let tape = dir.clone();
    let response = ack.clone();
    let (templates, trigger_deps) = thread::scope(|scope| {
        let server = scope.spawn(|| {
            let start = Instant::now();
            let request = loop {
                if let Some(incoming) = lane.try_begin().unwrap() {
                    break receive(incoming);
                }
                assert!(start.elapsed() < Duration::from_secs(10));
                thread::yield_now();
            };
            // Lose an answer after receiving the entire prepare frame.
            // The desk may recover only the identical issuance, templates, and triggers.
            let request = if passive {
                let original = request.payload.clone();
                drop(request);
                let retry = loop {
                    if let Some(incoming) = lane.try_begin().unwrap() {
                        break receive(incoming);
                    }
                    assert!(start.elapsed() < Duration::from_secs(10));
                    thread::yield_now();
                };
                assert_eq!(retry.payload, original);
                retry
            } else {
                request
            };
            let message: Value = serde_json::from_slice(&request.payload).unwrap();
            assert_eq!(message["kind"], "prepare_grant");
            assert_eq!(message["seq"], 8);
            let templates: Vec<Vec<u8>> =
                serde_json::from_value(message["requests"].clone()).unwrap();
            let trigger_deps: Vec<Vec<u8>> =
                serde_json::from_value(message["triggers"].clone()).unwrap();
            request
                .reply(true, &serde_json::to_string(&response).unwrap())
                .unwrap();
            (templates, trigger_deps)
        });
        let prepared = handle
            .prepare_grant(
                publication,
                &orders,
                Some(&plan),
                &Submitter::decisions(&tape),
                &Submitter::new(&tape),
            )
            .unwrap();
        assert_eq!(prepared.ack, ack);
        assert!(prepared.unavailable.is_empty());
        // No Unix sockets are pre-opened by decide for guarded entry orders.
        assert!(socket.try_begin().unwrap().is_none());
        server.join().unwrap()
    });
    if passive {
        // A later WAL decision is staged but never reaches custody
        // readiness. Its predecessor must still remain authorized.
        committed.seq = 9;
        committed.digest = [9; 32];
        committed.policy = Some(
            intake::execution::PolicyBinding::successor(
                &owner,
                committed.policy,
                committed.digest,
            )
            .unwrap()
            .policy,
        );
        let successor = handle.recorded(2, &committed).unwrap();
        let mut expired = orders.clone();
        expired[0].deadline_monotonic_ns = start;
        let error = handle.prepare_grant(
            successor,
            &expired,
            Some(&plan),
            &Submitter::decisions(&tape),
            &Submitter::new(&tape),
        );
        assert!(matches!(error, Err(reason) if reason == "stale preparation"));
        assert!(authorized(&orders[0], publication.seq, &handle.current));
        publish(1);
    }
    // Verify exact EXEC-side reconstruction of `Live` from the wire `prepare_grant`
    // `requests` (templates) + `triggers` (encoded MarketReads) sent by `decide`.
    let decoded_deps: Vec<Dependency> = trigger_deps
        .iter()
        .map(|raw| {
            let read: MarketRead = view::encoding::decode_all(raw).unwrap();
            Dependency::from_market_read(&read).unwrap()
        })
        .collect();
    let mut exec_bindings = Bindings::new(&decoded_deps).unwrap();
    let mut exec_columns = BTreeMap::<u64, usize>::new();
    let mut exec_alternatives = Vec::new();
    let mut exec_regions = Vec::new();
    let mut exec_dispatches: Vec<Vec<(usize, usize, Vec<u8>)>> = Vec::new();
    for (slot, (tpl_bytes, orig_req)) in templates.iter().zip(orders.iter()).enumerate() {
        let mut tpl: Exercise = view::encoding::decode_all(tpl_bytes).unwrap();
        assert!(tpl
            .reads
            .iter()
            .all(|read| read.cell_sequence == 0 && read.valid_ns.is_none()));
        tpl.request.deadline_monotonic_ns = orig_req.deadline_monotonic_ns;
        let conditions = exec_bindings.bind(&tpl.request).unwrap();
        let (_, reads) = exec_bindings
            .authorization(&tpl.request.client_order_id)
            .unwrap();
        assert_eq!(reads.len(), tpl.reads.len());
        let auth = Authorization::new(&tpl.request, tpl.request.deadline_monotonic_ns).unwrap();
        let alt = tpl.request.decision.as_ref().unwrap().alternative;
        let region_idx = *exec_columns.entry(alt).or_insert_with(|| {
            let idx = exec_regions.len();
            exec_alternatives.push(alt);
            exec_regions.push(Region {
                orders: Vec::new(),
                conditions: Vec::new(),
                certificate: version,
                valid_from_ns: 0,
            });
            exec_dispatches.push(Vec::new());
            idx
        });
        let mut wire = Vec::new();
        GrantTrigger::prepare(&mut wire, slot, reads.len());
        exec_dispatches[region_idx].push((slot, reads.len(), wire));
        exec_regions[region_idx].conditions.extend(conditions);
        exec_regions[region_idx].orders.push((tpl.request, auth));
    }
    let mut exec_feed = ChangesReader::open(&ring.with_extension("changes")).unwrap();
    let mut exec_cells = CellsReader::open(&ring.with_extension("cells")).unwrap();
    let mut exec_live = exec_bindings
        .compile(exec_regions)
        .unwrap()
        .attach(&mut exec_cells, exec_feed.position())
        .unwrap();
    exec_live.prime(&mut exec_cells).unwrap();
    let failed_cols: BTreeSet<u64> = orders
        .iter()
        .filter(|o| ack.failed.contains_key(&o.client_order_id))
        .map(|o| o.decision.as_ref().unwrap().alternative)
        .collect();
    for (region_idx, alt) in exec_alternatives.iter().enumerate() {
        if failed_cols.contains(alt) {
            exec_live.withdraw_region(region_idx).unwrap();
        }
    }
    let mut fired: Vec<(usize, Vec<u8>)> = Vec::new();
    let mut emit = |trigger: desk::hot_path::Trigger<'_>, mut reads: &[MarketRead]| {
        for (slot, read_count, wire) in &mut exec_dispatches[trigger.region] {
            let (own, rest) = reads.split_at(*read_count);
            reads = rest;
            GrantTrigger::bind(wire, 8, trigger.deadline_monotonic_ns, own);
            fired.push((*slot, wire.clone()));
        }
        assert!(reads.is_empty());
    };
    exec_live.authorize(&mut emit).unwrap();
    publish(2);
    if sweep {
        publish_depth(6, asks.len());
    }
    while exec_live.poll(&mut exec_feed, &mut emit).unwrap() {}
    let decode = |payload: &[u8], slot: usize| {
        let trigger = GrantTrigger::decode(payload).unwrap().unwrap();
        assert_eq!((trigger.seq, trigger.slot), (8, slot));
        let mut exercise = view::encoding::decode_all::<Exercise>(&templates[slot]).unwrap();
        assert!(exercise
            .reads
            .iter()
            .all(|read| read.cell_sequence == 0 && read.valid_ns.is_none()));
        assert!(payload.len() < templates[slot].len());
        trigger.apply(&mut exercise).unwrap();
        exercise
    };
    let expected_count = if peer_column.is_some() && !refuse_peer { 2 } else { 1 };
    assert_eq!(fired.len(), expected_count);
    let exercise = decode(&fired[0].1, fired[0].0);
    let mut expected = order;
    if peer_column == Some(0) {
        expected.deadline_monotonic_ns = orders[1].deadline_monotonic_ns;
    }
    assert!(exercise.request == expected);
    assert_eq!(exercise.reads.len(), 2);
    assert!(exercise
        .reads
        .iter()
        .all(|read| read.generation == 2 && read.version == version));
    assert_eq!(exercise.reads[0].cut, if sweep { 6 } else { 5 });
    assert_eq!(exercise.reads[0].valid_ns, Some(ticks[2].0));
    assert_eq!(exercise.reads[0].cell_sequence, 6);
    assert_eq!(exercise.reads[1].cell_sequence, if sweep { 6 } else { 2 });
    assert!(exercise.reads[1].source == depth);
    assert_eq!(exercise.reads[1].max_age_ns, u64::MAX);
    if !sweep {
        assert_eq!(exercise.reads[1].stamp.monotonic_ns, stamp.monotonic_ns);
    }
    assert_eq!(
        grant["market_sha256"],
        json!(MarketRead::commitment(&exercise.reads))
    );
    if peer_column.is_some() && !refuse_peer {
        let other = decode(&fired[1].1, fired[1].0);
        assert!(other.request == orders[1]);
        if peer_column == Some(0) {
            assert!(other.reads == exercise.reads[1..]);
        } else {
            assert!(other.reads == exercise.reads);
        }
    }
    if peer_column == Some(1) && !refuse_peer {
        let mut cancels = orders.clone();
        for order in &mut cancels {
            order.act = Act::Cancel {
                client_order_id: order.client_order_id.clone(),
            };
            order.client_order_id.push_str("-cancel");
            order.guards.clear();
        }
        let mut receipt = ack.clone();
        receipt.binding = intake::execution::PolicyBinding::successor(&owner, Some(ack.binding.policy), [9; 32]).unwrap();
        receipt.seq += 1;
        receipt.through += 1;
        receipt.ready = cancels.iter().map(|r| r.client_order_id.clone()).collect();
        committed = intake::execution::IssuanceReceipt {
            seq: 9, policy: Some(receipt.binding.policy), digest: [9; 32],
        };
        let replacement = handle.recorded(2, &committed).unwrap();
        assert!(authorized(&orders[0], publication.seq, &handle.current));
        let mut refused = receipt.clone();
        for id in refused.ready.drain(..) {
            refused.failed.insert(id, "preparation failed".into());
        }
        assert!(handle.arm(replacement, &cancels, None, refused, vec![], &Submitter::new(&tape)).is_err());
        assert!(authorized(&orders[0], publication.seq, &handle.current));
        assert!(handle.arm(publication, &orders, Some(&plan), ack.clone(), vec![], &Submitter::new(&tape)).is_err());
        let mut prepared = handle
            .arm(replacement, &cancels, None, receipt, vec![], &Submitter::new(&tape))
            .unwrap();
        assert!(!authorized(&orders[0], publication.seq, &handle.current));
        let packets: Vec<_> = cancels
            .iter()
            .enumerate()
            .map(|(slot, order)| {
                let packet = receive(
                    socket
                        .try_begin()
                        .unwrap()
                        .expect("both cancels before any reply"),
                );
                let trigger = GrantTrigger::decode(&packet.payload).unwrap().unwrap();
                assert_eq!(
                    (trigger.seq, trigger.slot, trigger.deadline),
                    (9, slot, order.deadline_monotonic_ns)
                );
                packet
            })
            .collect();
        for packet in packets.into_iter().rev() {
            packet.reply(true, "cancel recorded").unwrap();
        }
        let sent = prepared.collect(&handle, &cancels);
        assert_eq!(sent.len(), 2);
        assert!(sent
            .iter()
            .all(|row| row["reply"]["Ok"] == "cancel recorded"));
    }
    committed.seq = 10;
    committed.digest = [10; 32];
    committed.policy = Some(intake::execution::PolicyBinding::successor(&owner, committed.policy, committed.digest).unwrap().policy);
    let withdrawal = handle.recorded(4, &committed).unwrap();
    handle.activate(withdrawal).unwrap();
    assert_eq!(handle.current.load(Ordering::Acquire), 10);
    drop(handle);
    assert!(socket.try_begin().unwrap().is_none());
    drop(socket);
    let previous = std::sync::Arc::clone(&snapshot.clocks);
    let (next, changed) = freeze(&mut folding, &mut market, priced.cut);
    snapshot.advance(&market, &mut source, &next.clocks, &changed).unwrap();
    assert!(snapshot.priced(&stream, 2, version, age).is_ok());
    drop(next);
    let (books, changed) = freeze(&mut folding, &mut market, priced.cut);
    let clocks = books.clocks.clone();
    drop(books);
    snapshot
        .refresh(&market, &mut source, &clocks, &changed)
        .unwrap();
    snapshot.freeze(&priced, version, clocks).unwrap();
    assert!(snapshot.priced(&stream, 2, version, age).is_err());
    assert_eq!(
        snapshot.priced(&depth, 2, version, age).unwrap().sequence,
        2
    );
    let rebuilt = view::market::MarketClocks::at(&market, priced.cut);
    assert_eq!(
        snapshot.clocks.observed(&book_key),
        rebuilt.observed(&book_key)
    );
    assert_eq!(
        snapshot.clocks.stream(&stream_key),
        rebuilt.stream(&stream_key)
    );
    market.retire_subscription(origin, 7, sibling_id, BookExtent::Full, 0);
    let (next, changed) = freeze(&mut folding, &mut market, priced.cut);
    assert_eq!(changed.len(), 1);
    delta.parent = Some(priced.cut);
    delta.revision += 1;
    delta.changed_slots.clone_from(&changed);
    let previous_touches = {
        let names = names(&market);
        economic.inputs.begin(|slot| names.get(slot)?.as_ref(), &delta, 0)
    };
    assert!(previous_touches.get(&book_key.0).is_some_and(|m| m.contains_key(&book_key.1)));
    economic.inputs.check((&book_key.0, &book_key.1), &next, false, true, false, |observed| {
        assert_eq!(observed, Some(stamp.monotonic_ns));
        Ok(1)
    }).unwrap();
    assert_eq!(economic.inputs.check((&book_key.0, &book_key.1), &next, false, true, false, |_| panic!()), Ok(1));
    economic.inputs.check((&peer_key.0, &peer_key.1), &next, false, true, false, |observed| {
        assert_eq!(observed, None);
        Ok(0)
    }).unwrap();
    economic.inputs.finish(&previous_touches);
    snapshot.advance(&market, &mut source, &next.clocks, &changed).unwrap();
    assert_eq!(snapshot.clocks.observed(&book_key), Some(later.monotonic_ns));
    drop(next);
    let (books, changed) = freeze(&mut folding, &mut market, priced.cut);
    assert!(changed.is_empty());
    let clocks = books.clocks.clone();
    drop(books);
    snapshot
        .refresh(&market, &mut source, &clocks, &changed)
        .unwrap();
    snapshot.freeze(&priced, version, clocks).unwrap();
    let rebuilt = view::market::MarketClocks::at(&market, priced.cut);
    assert_eq!(
        snapshot.clocks.observed(&book_key),
        rebuilt.observed(&book_key)
    );
    assert_eq!(
        snapshot.clocks.stream(&stream_key),
        rebuilt.stream(&stream_key)
    );
    assert_eq!(
        snapshot.clocks.observed(&book_key).unwrap(),
        stamp.monotonic_ns
    );
    market.retire_origin(origin);
    let (next, changed) = freeze(&mut folding, &mut market, priced.cut);
    delta.revision += 1;
    delta.changed_slots.clone_from(&changed);
    let retired = {
        let names = names(&market);
        economic.inputs.begin(|slot| names.get(slot)?.as_ref(), &delta, 0)
    };
    assert!(previous_touches.get(&book_key.0).is_some_and(|m| m.contains_key(&book_key.1)));
    assert!(!retired.get(&book_key.0).is_some_and(|m| m.contains_key(&book_key.1)));
    economic.inputs.check((&book_key.0, &book_key.1), &next, false, true, false, |observed| {
        assert_eq!(observed, None);
        Ok(0)
    }).unwrap();
    snapshot.advance(&market, &mut source, &next.clocks, &changed).unwrap();
    assert!(snapshot.priced(&depth, 2, version, age).is_ok());
    drop(next);
    let (books, changed) = freeze(&mut folding, &mut market, priced.cut);
    let clocks = books.clocks.clone();
    drop(books);
    snapshot
        .refresh(&market, &mut source, &clocks, &changed)
        .unwrap();
    snapshot.freeze(&priced, version, clocks).unwrap();
    assert!(snapshot.priced(&depth, 2, version, age).is_err());
    assert!(snapshot.clocks.observed(&book_key).is_none());
    assert_eq!(previous.observed(&book_key).unwrap(), later.monotonic_ns);
    std::fs::remove_dir_all(dir).unwrap();
}

/// The fold thread's read of a bare market at `cut`: its clocks and the slots it published
/// through [`crate::Folding`], with every book indexed under those clocks.
fn freeze(
    folding: &mut crate::Folding,
    market: &mut view::Market,
    cut: u64,
) -> (Arc<desk::outcome::menu::BookIndex>, std::collections::BTreeSet<usize>) {
    let (clocks, changed) = folding.observe(market, cut, false, false);
    let folded = view::Folded { view: view::View::new(), market: market.clone() };
    let mut index = desk::outcome::menu::BookIndex::at(&folded);
    index.clocks = clocks;
    (Arc::new(index), changed)
}

/// Each market slot's book name.
fn names(market: &view::Market) -> Vec<Option<(String, view::Key)>> {
    market.cells().iter()
        .map(|cell| Some((cell.origin.clone(), view::scoped_key(cell.listing.id()))))
        .collect()
}
