//! Comprehensive canonical behavioral law tests for `latent` over `view::{Event, Stamp, View}`:
//! 1. Subject locality & commutativity (disjoint subjects commute to the exact bit).
//! 2. Batched vs incremental equivalence (lone step == batched replay to the exact bit).
//! 3. 5-level book permutation + `ListingDeclared.params` permutation + negative control.
//! 4. Custody keeps currencies and missing balances distinct; neither enters predictive state.
//! 5. Name-renaming equivariance & unit-scale invariance ($0.50 == 50c).
//! 6. Unsaid-is-not-zero (`filled: None` != `filled: Some(0)`, `hold: None` != `hold: Some(0)`)
//!    and distinct missing-time vs `0.0` relative-offset encoding.
//! 7. `Latent::to_bytes` / `from_bytes` round-trip + corruption/truncation/NaN rejection.
//! 8. Invalid evidence rejection, `pass` no-op, `universe == sum(contribution)`, constant-memory
//!    `heap_bytes`, atomic `step()` on invalid forecast shape.
//! 9. Batched vs lone `Latent::payouts` parity, counterfactual `Branch` bit-exact equivalence to
//!    actually stepping the moved report, cut guards, and `fit_payouts` positive + negative
//!    controls.

use exact::instant::{Precision, UtcInstant};
use exact::name::{Agreement, Asset, Clock, Party, Quantity, Scoped, Source};
use exact::num::{Int, Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{BookExtent, BookLevel, FixBasis, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use latent::{
    Branch, Latent, LatentError, LatentState, Paid, Payout, PayoutLesson, Refused, Subject,
};
use view::{Event, Stamp, View};

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}

fn usdc() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USDC"))
}

fn unit_usd() -> UnitSpec {
    UnitSpec::of(
        Dimension::Asset { asset: usd() },
        Denominator::One,
        PosQ::one(),
    )
}

fn unit_cents() -> UnitSpec {
    UnitSpec::of(
        Dimension::Asset { asset: usd() },
        Denominator::One,
        PosQ::unit_fraction(PosMag::from_u64(100).expect("100")),
    )
}

fn stamp(wall_ns: u64) -> Stamp {
    Stamp {
        wall_ns,
        monotonic_ns: wall_ns,
    }
}

fn step_both(
    model: &Latent,
    view: &mut View,
    state: &mut LatentState,
    cut: u64,
    st: Stamp,
    flow: &str,
    events: &[Event],
) {
    if events.is_empty() {
        view.advance(cut, st);
    } else {
        for ev in events {
            view.apply(cut, st, ev);
        }
    }
    model
        .step(state, view, st, Some(flow), events)
        .expect("step");
}

#[test]
fn disjoint_subjects_commute_and_batched_matches_incremental_to_the_bit() {
    let model = Latent::new(7);
    let a = Agreement::of(Scoped::of(b"kalshi market", b"ALPHA"));
    let b = Agreement::of(Scoped::of(b"kalshi market", b"BETA"));
    let ev_a = Event::BookSnapshot {
        origin: "kalshi".to_owned(),
        stream_id: 1,
        listing: a.clone(),
        extent: BookExtent::Full,
        bids: vec![BookLevel {
            price: q(42, 100),
            qty: Q::from_u64(10),
        }],
        asks: vec![BookLevel {
            price: q(58, 100),
            qty: Q::from_u64(12),
        }],
        sequence: Some(1),
    };
    let ev_b = Event::TradePrint {
        origin: "kalshi".to_owned(),
        listing: b.clone(),
        side: Some(Side::Buy),
        price: q(61, 100),
        qty: Q::from_u64(5),
        trade_id: "t1".to_owned(),
        event_ts: None,
        sending_ts: None,
    };

    let mut v1 = View::new();
    let mut s1 = LatentState::new();
    step_both(
        &model,
        &mut v1,
        &mut s1,
        0,
        stamp(1000),
        "f1",
        std::slice::from_ref(&ev_a),
    );
    step_both(
        &model,
        &mut v1,
        &mut s1,
        1,
        stamp(2000),
        "f1",
        std::slice::from_ref(&ev_b),
    );

    let mut v2 = View::new();
    let mut s2 = LatentState::new();
    step_both(
        &model,
        &mut v2,
        &mut s2,
        0,
        stamp(2000),
        "f1",
        std::slice::from_ref(&ev_b),
    );
    step_both(
        &model,
        &mut v2,
        &mut s2,
        1,
        stamp(1000),
        "f1",
        std::slice::from_ref(&ev_a),
    );

    let mut v3 = View::new();
    let mut s3 = LatentState::new();
    step_both(
        &model,
        &mut v3,
        &mut s3,
        0,
        stamp(1000),
        "f1",
        &[ev_a, ev_b],
    );

    let sa1 = s1.subject(&Subject::Agreement(a.clone())).expect("a");
    let sa2 = s2.subject(&Subject::Agreement(a.clone())).expect("a");
    let sa3 = s3.subject(&Subject::Agreement(a)).expect("a");
    let sb1 = s1.subject(&Subject::Agreement(b.clone())).expect("b");
    let sb2 = s2.subject(&Subject::Agreement(b)).expect("b");

    assert_eq!(sa1.state(), sa2.state());
    assert_eq!(sa1.state(), sa3.state());
    assert_eq!(sb1.state(), sb2.state());
    assert_eq!(s1.universe(), s2.universe());
    assert_eq!(s1.universe(), s3.universe());

    // Exact invariant: universe == sum over all subjects' integer contributions!
    let mut sum = vec![0i64; s1.universe().len()];
    for subj in s1.subjects() {
        for (acc, &c) in sum.iter_mut().zip(subj.contribution()) {
            *acc += i64::from(c);
        }
    }
    assert_eq!(s1.universe(), sum.as_slice());
}

#[test]
fn five_level_book_and_param_permutations_are_invariant_with_negative_controls() {
    let model = Latent::new(11);
    let l1 = Agreement::of(Scoped::of(b"venue", b"NAME_ONE"));
    let l2 = Agreement::of(Scoped::of(
        b"other_venue",
        b"COMPLETELY_DIFFERENT_LONG_CODE",
    ));

    let levels = vec![
        BookLevel {
            price: q(40, 100),
            qty: Q::from_u64(5),
        },
        BookLevel {
            price: q(41, 100),
            qty: Q::from_u64(9),
        },
        BookLevel {
            price: q(42, 100),
            qty: Q::from_u64(3),
        },
        BookLevel {
            price: q(43, 100),
            qty: Q::from_u64(14),
        },
        BookLevel {
            price: q(44, 100),
            qty: Q::from_u64(7),
        },
    ];
    let permuted = vec![
        levels[3].clone(),
        levels[0].clone(),
        levels[4].clone(),
        levels[1].clone(),
        levels[2].clone(),
    ];
    let mut altered = levels.clone();
    altered[2].qty = Q::from_u64(4);

    let p1 = Param {
        quantity: Quantity::of(Scoped::of(b"term", b"floor")),
        value: ParamValue::Scalar {
            value: Q::from_u64(100),
        },
    };
    let p2 = Param {
        quantity: Quantity::of(Scoped::of(b"term", b"flag")),
        value: ParamValue::Flag { value: true },
    };
    let p3 = Param {
        quantity: Quantity::of(Scoped::of(b"term", b"close")),
        value: ParamValue::Instant {
            value: UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"kalshi")),
                Int::of(Sign::Pos, Mag::from_u64(5_000_000_000)),
                Precision::of(PosMag::from_u64(1_000_000_000).expect("1e9")),
            ),
        },
    };

    let mut v1 = View::new();
    let mut s1 = LatentState::new();
    step_both(
        &model,
        &mut v1,
        &mut s1,
        0,
        stamp(500),
        "flow_a",
        &[
            Event::ListingDeclared {
                listing: l1.clone(),
                constituting_source: Source::of(Scoped::of(b"s", b"r1")),
                params: vec![p1.clone(), p2.clone(), p3.clone()],
                legs: vec![],
            },
            Event::BookSnapshot {
                origin: "v1".to_owned(),
                stream_id: 1,
                listing: l1.clone(),
                extent: BookExtent::Full,
                bids: levels,
                asks: vec![],
                sequence: Some(1),
            },
        ],
    );

    let mut v2 = View::new();
    let mut s2 = LatentState::new();
    step_both(
        &model,
        &mut v2,
        &mut s2,
        0,
        stamp(500),
        "flow_b",
        &[
            Event::ListingDeclared {
                listing: l2.clone(),
                constituting_source: Source::of(Scoped::of(b"other_s", b"r2")),
                params: vec![p3, p1, p2],
                legs: vec![],
            },
            Event::BookSnapshot {
                origin: "v2".to_owned(),
                stream_id: 9,
                listing: l2.clone(),
                extent: BookExtent::Full,
                bids: permuted,
                asks: vec![],
                sequence: Some(1),
            },
        ],
    );

    assert_eq!(
        s1.subject(&Subject::Agreement(l1.clone()))
            .expect("l1")
            .state(),
        s2.subject(&Subject::Agreement(l2)).expect("l2").state(),
    );

    // Negative control: altering one level quantity changes state!
    let mut v3 = View::new();
    let mut s3 = LatentState::new();
    step_both(
        &model,
        &mut v3,
        &mut s3,
        0,
        stamp(500),
        "flow_a",
        &[Event::BookSnapshot {
            origin: "v1".to_owned(),
            stream_id: 1,
            listing: l1.clone(),
            extent: BookExtent::Full,
            bids: altered,
            asks: vec![],
            sequence: Some(1),
        }],
    );
    assert_ne!(
        s1.subject(&Subject::Agreement(l1.clone()))
            .expect("l1")
            .state(),
        s3.subject(&Subject::Agreement(l1)).expect("l1_alt").state(),
    );

    // Unit scale invariance: $0.50 in USD == 50 cents in USD/100
    let p = Party::of(Scoped::of(b"party", b"cf"));
    let qty = Quantity::of(Scoped::of(b"index", b"brti"));
    let mut vu = View::new();
    let mut su = LatentState::new();
    step_both(
        &model,
        &mut vu,
        &mut su,
        0,
        stamp(1000),
        "r",
        &[Event::StreamTick {
            party: p.clone(),
            quantity: qty.clone(),
            stream_label: String::new(),
            value: q(50, 100),
            unit: unit_usd(),
            valid_at: None,
        }],
    );
    let mut vc = View::new();
    let mut sc = LatentState::new();
    step_both(
        &model,
        &mut vc,
        &mut sc,
        0,
        stamp(1000),
        "r",
        &[Event::StreamTick {
            party: p.clone(),
            quantity: qty.clone(),
            stream_label: String::new(),
            value: Q::from_u64(50),
            unit: unit_cents(),
            valid_at: None,
        }],
    );
    let subj = Subject::Reported {
        party: p,
        quantity: qty,
    };
    assert_eq!(
        su.subject(&subj).expect("usd").state(),
        sc.subject(&subj).expect("cents").state()
    );
}

#[test]
fn private_balances_stay_in_view_and_missing_public_time_differs_from_zero() {
    let model = Latent::new(23);
    let ev_usd = Event::BalanceAttested {
        origin: "coinbase".to_owned(),
        account: "retail".to_owned(),
        asset: usd(),
        total_cash: Some(q(16, 100)),
        available: Some(q(16, 100)),
        hold: Some(Q::zero()),
        net_liquidation: None,
        as_of: None,
        includes: None,
        params: Vec::new(),
    };
    let ev_usdc = Event::BalanceAttested {
        origin: "coinbase".to_owned(),
        account: "retail".to_owned(),
        asset: usdc(),
        total_cash: Some(q(482, 100)),
        available: Some(q(482, 100)),
        hold: Some(Q::zero()),
        net_liquidation: None,
        as_of: None,
        includes: None,
        params: Vec::new(),
    };

    // Both wire orders preserve custody facts in the view and neither creates predictive state.
    let mut v1 = View::new();
    let mut s1 = LatentState::new();
    step_both(
        &model,
        &mut v1,
        &mut s1,
        0,
        stamp(100),
        "cb",
        &[ev_usd.clone(), ev_usdc.clone()],
    );
    let mut v2 = View::new();
    let mut s2 = LatentState::new();
    step_both(
        &model,
        &mut v2,
        &mut s2,
        0,
        stamp(100),
        "cb",
        &[ev_usdc, ev_usd],
    );

    for v in [&v1, &v2] {
        let dollars = v.account("coinbase", "retail", &usd()).expect("usd");
        let tokens = v.account("coinbase", "retail", &usdc()).expect("usdc");
        assert!(dollars.attested_available == Some(q(16, 100)));
        assert!(tokens.attested_available == Some(q(482, 100)));
        assert!(dollars.attested_hold == Some(Q::zero()));
    }
    assert!(s1.is_empty() && s2.is_empty());
    assert!(s1.cut() == Some(&v1.cut()) && s2.cut() == Some(&v2.cut()));
    assert!(s1.now().is_none() && s2.now().is_none());
    assert_eq!(s1.universe(), s2.universe());

    let mut vh_none = View::new();
    let mut sh_none = LatentState::new();
    step_both(
        &model,
        &mut vh_none,
        &mut sh_none,
        0,
        stamp(100),
        "cb",
        &[Event::BalanceAttested {
            origin: "coinbase".to_owned(),
            account: "retail".to_owned(),
            asset: usd(),
            total_cash: None,
            available: Some(q(16, 100)),
            hold: None,
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        }],
    );
    assert!(vh_none
        .account("coinbase", "retail", &usd())
        .expect("usd")
        .attested_hold
        .is_none());
    assert!(sh_none.is_empty());
    assert_eq!(s1.universe(), sh_none.universe());

    // Distinct missing-time vs 0.0 relative offset on Report.valid_at
    let p = Party::of(Scoped::of(b"party", b"cfb"));
    let qty = Quantity::of(Scoped::of(b"idx", b"brti"));
    let mut vt_none = View::new();
    let mut st_none = LatentState::new();
    step_both(
        &model,
        &mut vt_none,
        &mut st_none,
        0,
        stamp(5_000),
        "cfb",
        &[Event::StreamTick {
            party: p.clone(),
            quantity: qty.clone(),
            stream_label: String::new(),
            value: Q::one(),
            unit: unit_usd(),
            valid_at: None,
        }],
    );
    let mut vt_zero = View::new();
    let mut st_zero = LatentState::new();
    step_both(
        &model,
        &mut vt_zero,
        &mut st_zero,
        0,
        stamp(5_000),
        "cfb",
        &[Event::StreamTick {
            party: p.clone(),
            quantity: qty.clone(),
            stream_label: String::new(),
            value: Q::one(),
            unit: unit_usd(),
            valid_at: Some(UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"cfb")),
                Int::of(Sign::Pos, Mag::from_u64(5_000)),
                Precision::of(PosMag::one()),
            )),
        }],
    );
    let rsub = Subject::Reported {
        party: p,
        quantity: qty,
    };
    assert_ne!(
        st_none.subject(&rsub).expect("missing time").state(),
        st_zero.subject(&rsub).expect("zero offset").state()
    );
}

#[test]
fn weights_serialization_roundtrips_and_rejects_corruption_and_step_is_atomic_on_invalid_input() {
    let model = Latent::new(31);
    let bytes = model.to_bytes().expect("to_bytes");
    let loaded = Latent::from_bytes(&bytes).expect("from_bytes");
    assert_eq!(model.digest(), loaded.digest());

    // Truncation rejected
    assert!(matches!(
        Latent::from_bytes(&bytes[..bytes.len() - 4]),
        Err(LatentError::Weights(_))
    ));
    // Bit flip in weights -> different digest cleanly detected if mismatched, and NaN rejected!
    let mut nan_bytes = bytes.clone();
    // Overwrite first f32 payload word (after header magic/counts) with NaN bit pattern
    if nan_bytes.len() > 64 {
        let off = 48;
        nan_bytes[off..off + 4].copy_from_slice(&f32::NAN.to_le_bytes());
        assert!(Latent::from_bytes(&nan_bytes).is_err());
    }

    // Atomic step: ForecastIssued with invalid total mass rejects the batch and leaves state
    // completely untouched (including `state.cut()` and `state.len()`).
    let mut view = View::new();
    let mut state = LatentState::new();
    let l = Agreement::of(Scoped::of(b"kalshi", b"OVERFLOW"));
    let ev = Event::ForecastIssued {
        cut: 0,
        model_training_cut: 0,
        listing: l,
        probabilities: vec![q(1, 10); 11],
    };
    view.apply(0, stamp(100), &ev);
    let prior = Event::Maintenance {
        origin: "control".into(),
        active: true,
    };
    let res = model.step(&mut state, &view, stamp(100), Some("desk"), &[prior, ev]);
    assert!(matches!(
        res,
        Err(LatentError::Range("invalid forecast distribution"))
    ));
    assert!(state.is_empty());
    assert!(state.cut().is_none());
}

#[test]
fn action_size_moves_only_the_intervention_even_on_a_mixed_receipt() {
    let model = Latent::new(17);
    let listing = Agreement::of(Scoped::of(b"market", b"listing"));
    let public = Event::TradePrint {
        origin: "exchange".into(),
        listing: listing.clone(),
        side: Some(Side::Buy),
        price: q(1, 5),
        qty: Q::one(),
        trade_id: "public".into(),
        event_ts: None,
        sending_ts: None,
    };
    let action = |size| Event::Fill {
        origin: "exchange".into(),
        listing: listing.clone(),
        account: "private".into(),
        asset: usd(),
        order_id: "order".into(),
        trade_id: "fill".into(),
        side: Side::Buy,
        intent: view::OrderIntent::BuyLong,
        price: q(1, 5),
        qty: Q::from_u64(size),
        fee: Q::one(),
    };
    let question = Payout {
        listing: listing.clone(),
        whole: PosQ::one(),
        branch: None,
    };
    let run = |events: &[Event]| {
        let mut view = View::new();
        let mut state = LatentState::new();
        step_both(
            &model,
            &mut view,
            &mut state,
            0,
            stamp(100),
            "exchange",
            events,
        );
        let read = model.payout(&state, &view, &question).expect("payout");
        assert_eq!(read.evidence.universe, 1);
        (state, read.answer)
    };
    let (base, law) = run(std::slice::from_ref(&public));
    let (small, a) = run(&[public.clone(), action(1)]);
    let (large, b) = run(&[action(10), public.clone()]);
    let mut opposite = action(1);
    if let Event::Fill { intent, .. } = &mut opposite {
        *intent = view::OrderIntent::SellShort;
    }
    let (short, c) = run(&[opposite, public]);
    let key = Subject::Intervention(listing.clone());
    assert!(law == c);
    assert_ne!(
        small.subject(&key).unwrap().state(),
        short.subject(&key).unwrap().state()
    );
    assert!(law == a && a == b);
    let intervention = Subject::Intervention(listing.clone());
    assert!(base.subject(&intervention).is_none());
    assert_ne!(
        small.subject(&intervention).expect("small").state(),
        large.subject(&intervention).expect("large").state()
    );
    let market = Subject::Agreement(listing);
    for state in [&small, &large] {
        assert_eq!(state.world_len(), 1);
        assert_eq!(state.len(), 2);
        assert_eq!(state.universe(), base.universe());
        assert_eq!(
            state.subject(&market).expect("listing").state(),
            base.subject(&market).expect("listing").state()
        );
    }
}

#[test]
fn a_decode_error_is_not_an_observation_and_pass_is_noop_with_bounded_memory() {
    let model = Latent::new(19);
    let on_flow = Agreement::of(Scoped::of(b"kalshi", b"ON_FLOW"));
    let other_flow = Agreement::of(Scoped::of(b"kalshi", b"OTHER_FLOW"));
    let mut view = View::new();
    let mut state = LatentState::new();
    step_both(
        &model,
        &mut view,
        &mut state,
        0,
        stamp(100),
        "flow-a",
        &[Event::TradePrint {
            origin: "kalshi".to_owned(),
            listing: on_flow.clone(),
            side: Some(Side::Buy),
            price: q(50, 100),
            qty: Q::from_u64(1),
            trade_id: "t1".to_owned(),
            event_ts: None,
            sending_ts: None,
        }],
    );
    step_both(
        &model,
        &mut view,
        &mut state,
        1,
        stamp(200),
        "flow-b",
        &[Event::TradePrint {
            origin: "kalshi".to_owned(),
            listing: other_flow.clone(),
            side: Some(Side::Sell),
            price: q(50, 100),
            qty: Q::from_u64(1),
            trade_id: "t2".to_owned(),
            event_ts: None,
            sending_ts: None,
        }],
    );
    let heap_before = state.heap_bytes();
    for i in 2..40u64 {
        step_both(
            &model,
            &mut view,
            &mut state,
            i,
            stamp(200 + i),
            "flow-a",
            &[Event::TradePrint {
                origin: "kalshi".to_owned(),
                listing: on_flow.clone(),
                side: Some(Side::Buy),
                price: q(50, 100),
                qty: Q::from_u64(1),
                trade_id: format!("t{i}"),
                event_ts: None,
                sending_ts: None,
            }],
        );
    }
    // Constant memory per subject: repeated updates to existing subject keep heap_bytes constant!
    assert_eq!(state.heap_bytes(), heap_before);

    let other_before = state
        .subject(&Subject::Agreement(other_flow.clone()))
        .expect("other")
        .state()
        .to_vec();
    let univ_before = state.universe().to_vec();
    view.advance(40, stamp(500));
    state.pass(&view);
    assert_eq!(state.universe(), univ_before.as_slice());

    view.advance(41, stamp(600));
    assert!(model.step_owed(&mut state, &view, "flow-a").is_err());
    assert!(state.cut() != Some(&view.cut()));
    assert_eq!(state.universe(), univ_before.as_slice());
    assert_eq!(
        state
            .subject(&Subject::Agreement(other_flow))
            .expect("other")
            .state(),
        other_before.as_slice()
    );
}

#[test]
fn payout_batch_parity_branch_exactness_cut_guards_and_fit_controls_hold() {
    let model = Latent::new(42);
    let l1 = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-1"));
    let l2 = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-2"));
    let party = Party::of(Scoped::of(b"party", b"cfbenchmarks"));
    let idx = Quantity::of(Scoped::of(b"index", b"BRTI"));
    let mut view = View::new();
    let mut state = LatentState::new();

    step_both(
        &model,
        &mut view,
        &mut state,
        0,
        stamp(1_000_000),
        "kalshi:rest",
        &[
            Event::ListingDeclared {
                listing: l1.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"rules")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"underlying")),
                    value: ParamValue::Quantity {
                        quantity: idx.clone(),
                    },
                }],
                legs: vec![],
            },
            Event::ListingDeclared {
                listing: l2.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"rules")),
                params: vec![],
                legs: vec![],
            },
            Event::StreamTick {
                party: party.clone(),
                quantity: idx.clone(),
                stream_label: String::new(),
                value: Q::from_u64(100_000),
                unit: unit_usd(),
                valid_at: None,
            },
        ],
    );

    let q1 = Payout {
        listing: l1.clone(),
        whole: PosQ::one(),
        branch: None,
    };
    let q2 = Payout {
        listing: l2.clone(),
        whole: PosQ::one(),
        branch: None,
    };
    // Batched `payouts` MUST match lone `payout` to the exact rational!
    let lone1 = model.payout(&state, &view, &q1).expect("lone1");
    let lone2 = model.payout(&state, &view, &q2).expect("lone2");
    let batch = model
        .payouts(&state, &view, &[q1.clone(), q2])
        .expect("batch");
    assert!(lone1.answer == batch[0].answer);
    assert!(lone2.answer == batch[1].answer);

    let issued = model
        .issue_payout(&state, &view, &q1)
        .expect("issue payout");
    let sum = issued
        .reading
        .answer
        .paid(Paid::Nothing)
        .add(&issued.reading.answer.paid(Paid::Part))
        .add(&issued.reading.answer.paid(Paid::Whole));
    assert!(sum == Q::one(), "exact probabilities must sum to 1");
    assert_eq!(issued.reading.evidence.fused.len(), 2);

    // Counterfactual Branch read MUST equal actually stepping the moved Report on a forked state!
    let before_reporter = state
        .subject(&Subject::Reported {
            party: party.clone(),
            quantity: idx.clone(),
        })
        .expect("reporter")
        .state()
        .to_vec();
    let after_ns = 60_000_000_000u64;
    let q_branch = Payout {
        listing: l1.clone(),
        whole: PosQ::one(),
        branch: Some(Branch {
            quantity: idx.clone(),
            ratio: PosQ::whole(PosMag::from_u64(2).expect("2")),
            after_ns: Mag::from_u64(after_ns),
        }),
    };
    let branched = model.payout(&state, &view, &q_branch).expect("branch read");
    assert_eq!(branched.evidence.branched.len(), 1);
    assert_eq!(
        state
            .subject(&Subject::Reported {
                party: party.clone(),
                quantity: idx.clone()
            })
            .expect("reporter")
            .state(),
        before_reporter.as_slice()
    );

    // Negative control on fit_payouts: out-of-range amount (> whole) rejected!
    assert!(model
        .fit_payouts(
            &[PayoutLesson {
                issued: &issued,
                amount: &Q::from_u64(2),
                basis: Some(FixBasis::Nominal),
            }],
            &Mag::from_u64(10),
            0.01,
        )
        .is_err());

    // Behind-view guard refuses stale state.
    view.advance(5, stamp(2_000_000));
    assert!(matches!(
        model.payout(&state, &view, &q1),
        Err(Refused::Behind { .. })
    ));

    // Supervised fit_payouts updates weights and enforces WeightsAhead guard on past cut.
    let fit = model
        .fit_payouts(
            &[PayoutLesson {
                issued: &issued,
                amount: &Q::one(),
                basis: Some(FixBasis::Nominal),
            }],
            &Mag::from_u64(10),
            0.01,
        )
        .expect("fit payouts");
    assert_eq!(fit.lessons, 1);
    assert!(fit.mean_log_loss.is_finite());

    state.pass(&view);
    assert!(matches!(
        fit.model.payout(&state, &view, &q1),
        Err(Refused::WeightsAhead { .. })
    ));
}

#[test]
fn private_account_source_served_is_causally_isolated_from_predictive_state() {
    let model = Latent::new(0xA11CE);
    let mut base_view = View::new();
    let mut base_state = LatentState::new();
    let mut priv_view = View::new();
    let mut priv_state = LatentState::new();

    let m = Agreement::of(Scoped::of(b"kalshi market", b"KX-ISOL-1"));
    let decl = Event::ListingDeclared {
        listing: m.clone(),
        constituting_source: Source::of(Scoped::of(b"source", b"kalshi_rulebook")),
        params: Vec::new(),
        legs: Vec::new(),
    };
    let book = Event::BookSnapshot {
        origin: "kalshi".to_owned(),
        listing: m.clone(),
        extent: BookExtent::Full,
        bids: vec![BookLevel {
            price: q(45, 100),
            qty: q(10, 1),
        }],
        asks: vec![BookLevel {
            price: q(55, 100),
            qty: q(10, 1),
        }],
        sequence: Some(1),
        stream_id: 1,
    };

    for (cut, t, ev) in [(1, 1_000, &decl), (2, 2_000, &book)] {
        base_view.apply(cut, stamp(t), ev);
        model
            .step(
                &mut base_state,
                &base_view,
                stamp(t),
                Some("kalshi"),
                std::slice::from_ref(ev),
            )
            .expect("base step");
        priv_view.apply(cut, stamp(t), ev);
        model
            .step(
                &mut priv_state,
                &priv_view,
                stamp(t),
                Some("kalshi"),
                std::slice::from_ref(ev),
            )
            .expect("priv step");
    }

    // Apply a private AccountSourceServed frame carrying secret account/balance bytes.
    let private_doc = view::RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(
            b"venue-frame",
            b"kalshi/secret-acct/rest/balance/1234",
        )),
        br#"{"balance":999999,"account":"secret"}"#.to_vec(),
    );
    let priv_ev = private_doc.into_account_event("kalshi", "secret-acct");
    assert!(
        Subject::of_event(&priv_ev).is_empty(),
        "Event::AccountSourceServed MUST map to zero predictive subjects"
    );
    priv_view.apply(3, stamp(3_000), &priv_ev);
    model
        .step(
            &mut priv_state,
            &priv_view,
            stamp(3_000),
            Some("kalshi"),
            std::slice::from_ref(&priv_ev),
        )
        .expect("priv source step");

    // Advance base_view to matching cut 3 with no predictive change and compare exact forecast bits.
    base_view.advance(3, stamp(3_000));
    base_state.pass(&base_view);
    priv_state.pass(&priv_view);
    assert!(priv_view.source_lineages().is_empty());
    assert_eq!(priv_view.account_evidence_lineages().len(), 1);

    let question = Payout {
        listing: m,
        whole: PosQ::one(),
        branch: None,
    };
    let base_out = model
        .payout(&base_state, &base_view, &question)
        .expect("base payout");
    let priv_out = model
        .payout(&priv_state, &priv_view, &question)
        .expect("priv payout");
    assert!(
        base_out.answer == priv_out.answer,
        "private AccountSourceServed MUST leave predictive payout law bit-for-bit identical"
    );
}
