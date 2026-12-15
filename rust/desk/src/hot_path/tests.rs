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
    let chain = Sha256::digest(source).into();
    OrderRequest {
        origin: origin.to_owned(),
        account: None,
        client_order_id: msg["market_id"].as_str().expect("id").to_owned(),
        act: Act::Enter {
            listing: Agreement::of(Scoped::of(origin.as_bytes(), code.as_bytes())),
            intent: OrderIntent::BuyLong,
            limit: intake::forecast::number(level[0].as_str().expect("price")).expect("decimal"),
            quantity: intake::forecast::number(level[1].as_str().expect("size")).expect("decimal"),
            immediate: true,
            post_only: false,
        },
        decision: Some(DecisionRef {
            menu: Sha256::digest(level.to_string()).into(),
            alternative: 0,
            cut: 1,
            chain,
        }),
        deadline_monotonic_ns: 100,
        guards: Vec::new(),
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
fn coherent_updates_tighten_deadline_and_offer_once() {
    let r = region();
    let sample = Change {
        key: 1,
        generation: 7,
        version: r.certificate,
        cut: 1,
        observed_ns: 10,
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
        json!(Sha256::digest(&bytes).to_vec())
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
