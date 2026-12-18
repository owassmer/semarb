use super::*;
use exact::name::{Agreement, Scoped};
use view::{Act, OrderIntent};

/// A take of the best recorded ask, including the complete size at that price. No order is sent.
fn take() -> OrderRequest {
    let source = include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    );
    let frame: Value = serde_json::from_slice(source).expect("recorded book");
    let msg = &frame["payload"]["msg"];
    let level = msg["no_dollars_fp"]
        .as_array()
        .expect("asks")
        .last()
        .expect("populated");
    let origin = frame["origin"].as_str().expect("origin");
    let code = msg["market_ticker"].as_str().expect("ticker");
    let chain = sha256_bytes(source);
    OrderRequest {
        origin: origin.to_owned(),
        account: None,
        client_order_id: msg["market_id"].as_str().expect("id").to_owned(),
        act: Act::Enter {
            listing: Agreement::of(Scoped::of(origin.as_bytes(), code.as_bytes())),
            intent: OrderIntent::BuyLong,
            limit: crate::forecast::number(level[0].as_str().expect("price")).expect("decimal"),
            quantity: crate::forecast::number(level[1].as_str().expect("size")).expect("decimal"),
            immediate: true,
            post_only: false,
        },
        decision: Some(DecisionRef {
            menu: sha256_bytes(level.to_string().as_bytes()),
            alternative: 0,
            cut: 1,
            chain,
        }),
        deadline_monotonic_ns: 100,
        guards: Vec::new(),
        contingent: None,
        semantic: None,
    }
}

fn region() -> Region {
    let order = take();
    let grant = Authorization::new(&order, 100).expect("grant");
    let condition = Condition {
        key: 1,
        generation: 7,
        version: grant.decision.menu,
        min_cut: 1,
        max_age_ns: 12,
        low: 1,
        high: i128::MAX,
    };
    Region {
        orders: vec![(order, grant)],
        conditions: vec![
            condition,
            Condition {
                key: 2,
                ..condition
            },
        ],
        certificate: condition.version,
        valid_from_ns: 1,
    }
}

#[test]
fn recorded_ladder_projection_and_clock_witness() {
    use market::{Cursor, Depth, Publication};
    use tape::shm::cells::{CellRead, NO_BOOK};
    let frame: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ))
    .expect("book");
    let payload = &frame["payload"];
    let offers = payload["msg"]["no_dollars_fp"].as_array().expect("asks");
    let mut total = exact::num::Q::zero();
    let mut asks = Vec::new();
    for pair in offers.iter().rev() {
        let number =
            |v: &Value| crate::forecast::number(v.as_str().expect("text")).expect("decimal");
        let price = number(&pair[0]);
        let qty = number(&pair[1]);
        total = total.add(&qty);
        let integer = |n: &exact::num::Q, factor| {
            let (x, scale) = view::decimal_units(&n.mul(&exact::num::Q::from_u64(factor)))
                .expect("scaled decimal");
            assert_eq!(scale, 0);
            x
        };
        asks.push((integer(&price, 10_000), integer(&qty, 100)));
    }
    let stamp_ns = payload["sending_ts_ms"].as_u64().expect("time") * 1_000_000;
    let mut cell = CellRead {
        seq: 2,
        receipt: 1,
        book_sequence: payload["seq"].as_u64().expect("seq"),
        wall_ns: stamp_ns,
        monotonic_ns: 42,
        stream_id: 1,
        epoch: 11,
        flags: 0,
        bids: Vec::new(),
        bid_scales: (4, 2),
        asks,
        ask_scales: (4, 2),
    };
    let mut order = take();
    let Act::Enter {
        limit, quantity, ..
    } = &mut order.act
    else {
        panic!()
    };
    *quantity = total;
    *limit = crate::forecast::number(offers[0][0].as_str().unwrap()).unwrap();
    let depth = Depth::compile(&order).expect("order");
    let publication = Publication {
        run: 7,
        slot: 4,
        stream_id: Some(1),
        generation: 1,
        version: sha256_bytes(payload.to_string().as_bytes()),
        cut: 2,
        stamp: view::Stamp {
            wall_ns: stamp_ns,
            monotonic_ns: 42,
        },
    };
    let cursor = || Cursor::new(10, 7, 4, 2);
    let change = cursor().depth(publication, &cell, 11, &depth);
    assert_eq!(change.value, Some(1));
    assert_eq!(change.observed_ns, 42);
    assert_eq!(change.cut, cell.receipt + 1);
    assert_eq!(
        cursor()
            .depth(
                Publication {
                    cut: cell.receipt,
                    ..publication
                },
                &cell,
                11,
                &depth
            )
            .value,
        None
    );
    let mut wrong_clock = publication;
    wrong_clock.stamp.monotonic_ns = wrong_clock.stamp.wall_ns;
    assert_eq!(cursor().depth(wrong_clock, &cell, 11, &depth).value, None);
    check_compiled_take(&cell, publication, &order);
    assert_eq!(
        cursor()
            .depth(
                Publication {
                    run: 8,
                    ..publication
                },
                &cell,
                11,
                &depth
            )
            .value,
        None
    );
    assert_eq!(cursor().depth(publication, &cell, 12, &depth).value, None);
    cell.asks.last_mut().unwrap().1 -= 1;
    assert_eq!(
        cursor().depth(publication, &cell, 11, &depth).value,
        Some(0)
    );
    cell.flags = NO_BOOK;
    assert_eq!(cursor().depth(publication, &cell, 11, &depth).value, None);
}

fn check_compiled_take(
    cell: &tape::shm::cells::CellRead,
    publication: market::Publication,
    request: &OrderRequest,
) {
    use market::{Bindings, Dependency, Input, Update};
    let mut order = request.clone();
    let decision = order.decision.as_mut().unwrap();
    decision.cut = publication.generation;
    decision.menu = publication.version;
    let Act::Enter { listing, limit, .. } = &order.act else {
        panic!()
    };
    let source = view::GuardSource::Book {
        origin: order.origin.clone(),
        listing: listing.clone(),
    };
    order.guards.push(view::QuoteGuard {
        source: source.clone(),
        low: None,
        high: Some(limit.clone()),
    });
    let dependency = Dependency {
        source,
        publication,
        sequence: cell.seq,
        input: Input::Book { epoch: cell.epoch },
        max_age_ns: 12,
    };
    let compile = |drop_depth| {
        assert!(Bindings::new(&[]).unwrap().bind(&order).is_err());
        assert!(Bindings::new(&[dependency.clone(), dependency.clone()]).is_err());
        let mut bindings = Bindings::new(std::slice::from_ref(&dependency)).unwrap();
        let mut conditions = bindings.bind(&order).unwrap();
        assert_eq!(conditions.len(), 2);
        if drop_depth {
            conditions.pop();
        }
        bindings.compile(vec![Region {
            conditions,
            orders: vec![(order.clone(), Authorization::new(&order, 100).unwrap())],
            certificate: publication.version,
            valid_from_ns: 1,
        }])
    };
    assert!(compile(true).is_err());
    let mut executor = compile(false).unwrap();
    let mut short = cell.clone();
    short.asks.pop();
    executor
        .apply(&[Update::Book(publication, &short)], 42, |_, _| {
            panic!("insufficient size")
        })
        .unwrap();
    let mut full = cell.clone();
    full.receipt += 1;
    full.seq += 2;
    full.monotonic_ns += 1;
    let next = market::Publication {
        stamp: view::Stamp {
            monotonic_ns: full.monotonic_ns,
            ..publication.stamp
        },
        cut: publication.cut + 1,
        ..publication
    };
    executor
        .apply(&[Update::Book(next, &full)], 43, |trigger, reads| {
            assert_eq!(trigger.reads.len(), 2);
            assert_eq!(reads.len(), 2);
            assert!(reads[0] == reads[1]);
            assert_eq!(reads[1].cut, next.cut);
            assert_eq!(reads[1].cell_sequence, full.seq);
            assert_eq!(reads[1].epoch, Some(full.epoch));
            assert!(reads[1].source == dependency.source);
            assert_eq!(trigger.deadline_monotonic_ns, 55);
            assert!(trigger.orders[0].0.act == order.act);
        })
        .unwrap();
    assert_eq!(executor.state(0), Some(State::Offered));
    executor.gap();
    assert_eq!(executor.state(0), Some(State::Offered));
    let mut duplicate = compile(false).unwrap();
    assert!(duplicate
        .apply(
            &[
                Update::Book(publication, cell),
                Update::Book(publication, cell)
            ],
            42,
            |_, _| panic!()
        )
        .is_err());
    assert_eq!(duplicate.state(0), Some(State::Withdrawn));
    let mut lapped = compile(false).unwrap();
    lapped.gap();
    lapped
        .apply(&[Update::Book(publication, cell)], 42, |_, _| panic!())
        .unwrap();
    assert_eq!(lapped.state(0), Some(State::Withdrawn));
    let mut replaced = compile(false).unwrap();
    let other = market::Publication {
        stream_id: Some(2),
        ..publication
    };
    replaced
        .apply(&[Update::Book(other, cell)], 42, |_, _| panic!())
        .unwrap();
    assert_eq!(replaced.state(0), Some(State::Withdrawn));
    let mut stale = compile(false).unwrap();
    stale
        .apply(&[Update::Book(publication, cell)], 54, |_, _| {
            panic!("expired depth")
        })
        .unwrap();
    stale
        .apply(&[Update::WithdrawBook(next)], 55, |_, _| panic!())
        .unwrap();
    assert_eq!(stale.state(0), Some(State::Withdrawn));
}

#[test]
fn stream_projection_values_each_publication_and_fires_at_the_first_recorded_crossing() {
    use market::{Cursor, Publication};
    use tape::shm::cells::{Cells, CellsReader, SeriesValue};
    use tape::shm::changes::{Change as Published, ChangesReader, Made};
    let csv = include_str!("../../../../rows/evidence/fixtures/kalshi/cfbenchmarks_brti_0436Z.csv");
    let path = std::env::temp_dir().join(format!(
        "udang-brti-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    std::fs::create_dir(&path).unwrap();
    let file = path.join("tape.cells");
    let writer = Cells::create(&file, 1).expect("one recorded series");
    let party: (&[u8], &[u8]) = (b"publisher", b"cf benchmarks");
    let name: (&[u8], &[u8]) = (b"cf benchmarks", b"BRTI");
    use exact::{
        name::Asset,
        num::PosQ,
        unit::{Denominator, Dimension, UnitSpec},
    };
    let mut bytes = Vec::new();
    UnitSpec::of(
        Dimension::Asset {
            asset: Asset::of(Scoped::of(b"asset", b"USD")),
        },
        Denominator::One,
        PosQ::one(),
    )
    .encode(&mut bytes);
    let slot = writer.series(party, name, b"BRTI", &bytes).unwrap();
    let other = writer
        .series(party, name, b"another statistic", &bytes)
        .unwrap();
    let mut reader = CellsReader::open(&file).unwrap();
    let mut feed = ChangesReader::open(&file.with_extension("changes")).unwrap();
    let mut changes = Vec::new();
    assert_eq!(reader.series(party, name, b"BRTI"), Some(slot));
    let run = reader.run();
    let mut cursor = Cursor::new(2, run, slot, 2);
    let mut r = region();
    r.conditions.remove(0);
    r.conditions[0].version = [5; 32];
    // First recorded observation above 47,210; use the exact path as the independent oracle.
    r.conditions[0].low = 4_721_000_000_000;
    let mut reactor = Reactor::compile(vec![r]).unwrap();
    let mut executor = None;
    let mut offered = Vec::new();
    let mut service_ns = Vec::with_capacity(csv.lines().count());
    let mut observed = Vec::new();
    let mut first = None;
    let mut count = 0;
    for line in csv
        .lines()
        .filter(|l| !l.as_bytes().first().is_some_and(|x| *x == b'#'))
    {
        let mut fields = line.split(',');
        let valid_ns = fields.next().expect("time").parse::<u64>().unwrap() * 1_000_000;
        let q = crate::forecast::number(fields.next().expect("value")).unwrap();
        let (value, scale) = view::decimal_units(&q).unwrap();
        count += 1;
        let monotonic_ns = tape::clock::now().monotonic_ns;
        let p = Publication {
            run,
            slot,
            stream_id: Some(1),
            generation: 7,
            version: [5; 32],
            cut: count + 1,
            stamp: view::Stamp {
                wall_ns: valid_ns,
                monotonic_ns,
            },
        };
        let s = SeriesValue {
            value,
            scale,
            flags: 0,
            valid_ns,
            receipt: count,
            wall_ns: valid_ns,
            monotonic_ns,
            stream_id: 1,
            seq: 0,
        };
        let cell_seq = writer.write_series(slot, &s);
        let made = Made {
            receipt: count,
            stream_id: s.stream_id,
            wall_ns: valid_ns,
            monotonic_ns,
        };
        writer
            .changes()
            .publish(
                made,
                &[Published::Series {
                    slot,
                    cell_seq,
                    value: tape::shm::changes::Value {
                        units: value,
                        scale,
                        flags: s.flags,
                        valid_ns,
                    },
                }],
            )
            .unwrap();
        let mut s = SeriesValue::default();
        assert!(reader.read_series(slot, &mut s));
        assert_eq!(s.seq, 2 * count);
        let pos = feed.position();
        if count == 1 {
            let wrong = market::Publication { slot: other, ..p };
            assert!(compiled_reprice(wrong, &s)
                .attach(&mut reader, pos)
                .is_err());
        }
        let compiled = executor
            .get_or_insert_with(|| compiled_reprice(p, &s).attach(&mut reader, pos).unwrap());
        let begin = tape::clock::now().monotonic_ns;
        let consumed = compiled
            .poll(&mut feed, |t, reads| {
                offered.push(t.reads[0].cut);
                assert_eq!(reads.len(), 1);
                assert_eq!(reads[0].stream_label.as_deref(), Some("BRTI"));
                assert_eq!(reads[0].stream_id, p.stream_id);
                assert_eq!(reads[0].cell_sequence, s.seq);
                assert_eq!(reads[0].valid_ns, Some(valid_ns));
                assert_eq!(reads[0].stamp.monotonic_ns, monotonic_ns);
                assert!(t.deadline_monotonic_ns <= monotonic_ns + reads[0].max_age_ns);
                assert!(
                    q.compare(&crate::forecast::number("14163001/300").unwrap())
                        != exact::num::Cmp::Less
                );
                assert_eq!(t.reads[0].cut, count + 1);
            })
            .unwrap();
        service_ns.push(tape::clock::now().monotonic_ns - begin);
        assert!(consumed);
        assert_eq!(feed.position(), count);
        let mut change = cursor.series(p, &s, 8, Some(valid_ns..=valid_ns));
        let actual = i64::try_from(change.value.expect("continuous")).unwrap();
        assert!(crate::liquidity::scaled_i64_to_q(actual, 8).unwrap() == q);
        if first.is_none() && q.compare(&exact::num::Q::from_u64(47_210)) != exact::num::Cmp::Less {
            first = Some(count + 1);
        }
        // The second, independent oracle uses the receipt number as its logical clock.
        change.observed_ns = count;
        reactor
            .apply(&[change], count, |t| observed.push(t.reads[0].cut))
            .unwrap();
        // A binary series must never be compared as a decimal mantissa.
        let mut binary = s.clone();
        binary.flags |= tape::shm::cells::BINARY;
        let mut decimal_only = Cursor::new(2, run, slot, s.seq);
        assert_eq!(decimal_only.series(p, &binary, 8, None).value, None);
        let mut lost = Cursor::new(2, run, slot, s.seq);
        let later = SeriesValue {
            seq: s.seq + 2,
            ..s.clone()
        };
        assert_eq!(lost.series(p, &later, 8, None).value, None);
        assert_eq!(lost.series(p, &s, 8, None).value, None);
    }
    assert!(!feed.next(&mut changes).unwrap());
    std::fs::remove_dir_all(path).unwrap();
    assert_eq!(count, 3383);
    assert_eq!(observed, vec![first.expect("crossing")]);
    assert_eq!(offered, observed);
    let executor = executor.unwrap();
    assert_eq!(executor.state(0), Some(State::Offered));
    assert_eq!(executor.state(1), Some(State::Armed));
    service_ns.sort_unstable();
    let quantile = |per_mille: usize| service_ns[(per_mille * service_ns.len()).div_ceil(1000) - 1];
    eprintln!(
        "BRTI publication read and predicate service ns n={} p50={} p99={} p99.9={} max={}",
        service_ns.len(),
        quantile(500usize),
        quantile(990),
        quantile(999),
        quantile(1000)
    );
}

fn compiled_reprice(
    p: market::Publication,
    cell: &tape::shm::cells::SeriesValue,
) -> market::Executor {
    use exact::name::{Party, Quantity};
    use market::{Bindings, Dependency, Input};
    let mut order = take();
    let Act::Enter {
        immediate,
        post_only,
        ..
    } = &mut order.act
    else {
        panic!()
    };
    *immediate = false;
    *post_only = true;
    let expiry = p.stamp.monotonic_ns + 60_000_000_000;
    order.deadline_monotonic_ns = expiry;
    let decision = order.decision.as_mut().unwrap();
    decision.cut = p.generation;
    decision.menu = p.version;
    let source = view::GuardSource::Stream {
        party: Party::of(Scoped::of(b"publisher", b"cf benchmarks")),
        quantity: Quantity::of(Scoped::of(b"cf benchmarks", b"BRTI")),
    };
    order.guards.push(view::QuoteGuard {
        source: source.clone(),
        low: Some(crate::forecast::number("14163001/300").unwrap()),
        high: None,
    });
    let inputs = [Dependency {
        source,
        publication: p,
        sequence: cell.seq,
        input: Input::Series {
            stream_label: "BRTI".to_owned(),
            valid: Some(cell.valid_ns..=u64::MAX),
        },
        max_age_ns: 60_000_000_000,
    }];
    // Keep a second quote live throughout the recording, so every tick
    // exercises the full predicate even after the first quote was offered.
    let mut adverse = order.clone();
    adverse.client_order_id.push_str("-adverse");
    adverse.guards[0].low = None;
    adverse.guards[0].high = Some(exact::num::Q::zero());
    let mut bindings = Bindings::new(&inputs).unwrap();
    let regions = [order, adverse]
        .into_iter()
        .map(|order| {
            let conditions = bindings.bind(&order).unwrap();
            let authorization = Authorization::new(&order, expiry).unwrap();
            Region {
                conditions,
                orders: vec![(order, authorization)],
                certificate: p.version,
                valid_from_ns: 1,
            }
        })
        .collect();
    bindings.compile(regions).unwrap()
}

#[test]
fn coherent_updates_tighten_deadline_and_offer_once() {
    let r = region();
    let sample = Change {
        key: 1,
        generation: 7,
        version: r.certificate,
        cut: 1,
        observed_ns: 10,
        observed_wall_ns: 110,
        value: Some(1),
    };
    let mut reactor = Reactor::compile(vec![r]).expect("publish");
    let mut hits = 0;
    let mut emit = |t: Trigger<'_>| {
        assert_eq!(t.deadline_monotonic_ns, 24);
        assert_eq!(t.orders[0].0.deadline_monotonic_ns, 24);
        assert_eq!(t.reads[0].cut, 3);
        assert_eq!(t.reads[1].cut, 2);
        hits += 1;
    };
    reactor
        .apply(&[sample], 10, &mut emit)
        .expect("first input");
    // Simultaneous book arrival and upstream departure must not emit between fields.
    reactor
        .apply(
            &[
                Change {
                    key: 2,
                    cut: 2,
                    observed_ns: 12,
                    ..sample
                },
                Change {
                    cut: 2,
                    value: Some(0),
                    ..sample
                },
            ],
            12,
            &mut emit,
        )
        .expect("atomic");
    reactor
        .apply(
            &[Change {
                cut: 3,
                observed_ns: 13,
                ..sample
            }],
            14,
            &mut emit,
        )
        .expect("crossing");
    reactor
        .apply(
            &[Change {
                cut: 4,
                observed_ns: 15,
                ..sample
            }],
            16,
            &mut emit,
        )
        .expect("consumed");
    assert_eq!(hits, 1);
    assert_eq!(reactor.state(0), Some(State::Offered));
    let mut overlapping = Reactor::compile(vec![region()]).unwrap();
    overlapping
        .apply(
            &[Change {
                key: 2,
                cut: 2,
                observed_ns: 12,
                ..sample
            }],
            12,
            |_| panic!(),
        )
        .unwrap();
    overlapping
        .apply(&[sample], 13, |t| {
            assert_eq!(t.reads[0].cut, 1);
            assert_eq!(t.reads[1].cut, 2);
            assert_eq!(t.deadline_monotonic_ns, 22);
        })
        .unwrap();
    assert_eq!(overlapping.state(0), Some(State::Offered));
}

#[test]
fn modified_orders_old_epochs_and_stale_or_reordered_data_cannot_fire() {
    let mut r = region();
    r.orders[0].0.account = Some("substitute".into());
    assert!(Reactor::compile(vec![r]).is_err());
    assert!(Reactor::compile(vec![region(), region()]).is_err());
    let sample = Change {
        key: 1,
        generation: 7,
        version: region().certificate,
        cut: 2,
        observed_ns: 10,
        observed_wall_ns: 110,
        value: Some(1),
    };
    for bad in [
        Change {
            value: None,
            ..sample
        },
        Change {
            generation: 8,
            ..sample
        },
        Change {
            version: [0; 32],
            ..sample
        },
        Change { cut: 1, ..sample },
        Change {
            observed_ns: 20,
            ..sample
        },
    ] {
        let mut reactor = Reactor::compile(vec![region()]).expect("publish");
        reactor.apply(&[sample], 10, |_| panic!()).expect("first");
        let result = reactor.apply(&[bad], 11, |_| panic!());
        assert_eq!(result.is_err(), bad.cut < 2 || bad.observed_ns > 11);
        reactor
            .apply(&[Change { key: 2, ..sample }], 12, |_| panic!())
            .expect("second");
        assert_eq!(reactor.state(0), Some(State::Withdrawn));
    }
    let mut reactor = Reactor::compile(vec![region()]).expect("publish");
    reactor.apply(&[sample], 10, |_| panic!()).expect("first");
    reactor
        .apply(
            &[Change {
                key: 2,
                cut: 3,
                observed_ns: 22,
                ..sample
            }],
            22,
            |_| panic!("frozen first input"),
        )
        .expect("second");
    assert!(reactor.apply(&[], 21, |_| panic!()).is_err());
}

#[test]
fn publication_binds_real_order_and_zero_column_but_deadline_can_tighten() {
    let mut order = take();
    let grant = Authorization::new(&order, 100).expect("column zero");
    let row = grant.json();
    assert_eq!(row["alternative"], 0);
    assert_eq!(row["expires_monotonic_ns"], 100);
    order.deadline_monotonic_ns = 0;
    let mut bytes = Vec::new();
    order.encode(&mut bytes);
    assert_eq!(
        row["request_sha256"],
        json!(sha256_bytes(&bytes).to_vec())
    );
    let mut decoded = view::encoding::decode_all::<OrderRequest>(&bytes).expect("round trip");
    decoded.deadline_monotonic_ns = 90;
    assert!(Authorization::new(&decoded, 100).expect("shorter") == grant);
    assert!(Authorization::new(&decoded, 101).expect("different expiry") != grant);
    let Act::Enter { intent, .. } = &mut decoded.act else {
        panic!("take")
    };
    *intent = OrderIntent::BuyShort;
    assert!(Authorization::new(&decoded, 100).expect("changed intent") != grant);
    decoded.decision = None;
    assert!(Authorization::new(&decoded, 100).is_err());
}

#[test]
fn activation_tracks_reversals_and_clock_boundaries_without_a_new_tick() {
    for reversed in [true, false] {
        let mut policy = region();
        policy.valid_from_ns = 15;
        let first = Change {
            key: 1,
            generation: 7,
            version: policy.certificate,
            cut: 1,
            observed_ns: 10,
            observed_wall_ns: 110,
            value: Some(1),
        };
        let mut reactor = Reactor::compile(vec![policy]).unwrap();
        reactor.prepare();
        reactor
            .apply(&[first, Change { key: 2, ..first }], 10, |_| panic!())
            .unwrap();
        if reversed {
            reactor
                .apply(
                    &[Change {
                        cut: 2,
                        observed_ns: 11,
                        value: Some(0),
                        ..first
                    }],
                    11,
                    |_| panic!(),
                )
                .unwrap();
        }
        // An in-band refresh after a crossing must not hide time spent
        // waiting for publication. A reversal must still suppress dispatch.
        reactor.apply(&[Change {
            key: 2, cut: 3, observed_ns: 12, ..first
        }], 12, |_| panic!()).unwrap();
        reactor.authorize(12, |_| panic!()).unwrap();
        reactor.apply(&[], 14, |_| panic!()).unwrap();
        let mut offered = false;
        reactor
            .apply(&[], 15, |trigger| {
                assert_eq!(trigger.crossing_ns, 10);
                assert_eq!(trigger.deadline_monotonic_ns, 22);
                offered = true;
            })
            .unwrap();
        assert_eq!(offered, !reversed);
        reactor.apply(&[], 16, |_| panic!()).unwrap();
    }
}

#[test]
fn retiring_one_dependency_preserves_independently_funded_regions() {
    let mut sibling = region();
    sibling.orders[0].0.client_order_id.push_str("-independent");
    sibling.orders[0].1 = Authorization::new(&sibling.orders[0].0, 100).unwrap();
    sibling.conditions[0].key = 3;
    let sample = Change {
        key: 2,
        generation: 7,
        version: sibling.certificate,
        cut: 1,
        observed_ns: 10,
        observed_wall_ns: 110,
        value: Some(1),
    };
    let mut reactor = Reactor::compile(vec![region(), sibling]).unwrap();
    reactor.prepare();
    reactor
        .apply(
            &[
                sample,
                Change { key: 1, ..sample },
                Change { key: 3, ..sample },
            ],
            10,
            |_| panic!(),
        )
        .unwrap();
    reactor.withdraw_key(1);
    let mut offered = Vec::new();
    reactor.authorize(11, |t| offered.push(t.region)).unwrap();
    assert_eq!(offered, vec![1]);
    assert_eq!(reactor.state(0), Some(State::Withdrawn));
}

#[test]
fn a_gap_before_acknowledgement_revokes_pending_crossings_permanently() {
    let mut reactor = Reactor::compile(vec![region()]).unwrap();
    reactor.prepare();
    let sample = Change {
        key: 1,
        generation: 7,
        version: region().certificate,
        cut: 1,
        observed_ns: 10,
        observed_wall_ns: 110,
        value: Some(1),
    };
    reactor
        .apply(&[sample, Change { key: 2, ..sample }], 10, |_| panic!())
        .unwrap();
    reactor.withdraw();
    reactor.prepare();
    assert!(reactor.authorize(11, |_| panic!()).is_err());
    assert!(!reactor.waiting());
    assert_eq!(reactor.state(0), Some(State::Withdrawn));
    assert_eq!(reactor.state(1), None);
}

#[test]
fn out_of_band_at_issuance_expires_without_a_second_crossing() {
    let mut plan = region();
    plan.valid_from_ns = 20;
    let sample = Change {
        key: 1, generation: 7, version: plan.certificate, cut: 2,
        observed_ns: 10, observed_wall_ns: 110, value: Some(1),
    };
    let mut reactor = Reactor::compile(vec![plan]).unwrap();
    reactor.apply(&[sample, Change { key: 2, ..sample }], 10, |_| panic!()).unwrap();
    assert!(reactor.waiting());
    let withdrawn = Change { cut: 3, observed_ns: 15, value: Some(0), ..sample };
    reactor.apply(&[withdrawn], 15, |_| panic!()).unwrap();
    assert!(!reactor.waiting());
    reactor.apply(&[], 20, |_| panic!()).unwrap();
    assert_eq!(reactor.state(0), Some(State::Armed));
    reactor.apply(&[], 100, |_| panic!()).unwrap();
    assert_eq!(reactor.state(0), Some(State::Expired));
    reactor.apply(&[sample], 101, |_| panic!()).unwrap();
    assert_eq!(reactor.state(0), Some(State::Expired));
}

#[test]
fn earlier_guard_deadline_dispatches_first_with_original_slots() {
    for prepared in [false, true] {
        let mut urgent = region();
        urgent.orders[0].0.client_order_id.push_str("-urgent");
        urgent.orders[0].1 = Authorization::new(&urgent.orders[0].0, 100).unwrap();
        urgent.conditions[0].max_age_ns = 2;
        let sample = Change {
            key: 1,
            generation: 7,
            version: urgent.certificate,
            cut: 1,
            observed_ns: 10,
            observed_wall_ns: 110,
            value: Some(1),
        };
        let urgent_id = urgent.orders[0].0.client_order_id.clone();
        let mut reactor = Reactor::compile(vec![region(), urgent]).unwrap();
        if prepared {
            reactor.prepare();
        }
        let mut offered = Vec::new();
        let mut record = |t: Trigger<'_>| {
            assert_eq!(t.region == 1, t.orders[0].0.client_order_id == urgent_id);
            offered.push((t.region, t.deadline_monotonic_ns));
        };
        reactor.apply(&[sample, Change { key: 2, ..sample }], 10, &mut record).unwrap();
        if prepared {
            reactor.authorize(11, record).unwrap();
        }
        assert_eq!(offered, [(1, 12), (0, 22)]);
    }
}
