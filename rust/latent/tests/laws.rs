//! Canonical behavioral law tests for `latent` over `view::{Event, Stamp, View}`:
//! 1. Subject locality & commutativity (disjoint subjects commute to the exact bit).
//! 2. Batched vs incremental equivalence (lone step == batched replay to the exact bit).
//! 3. Unordered set invariance (book levels & listing params in any permutation -> exact same bits).
//! 4. Name-renaming equivariance (consistent renaming -> exact same state & payout law).
//! 5. Unit scale invariance (dollars vs cents -> exact same bits).
//! 6. Owed-frame widening (touches strictly subjects observed on that flow).
//! 7. Cut-guarded exact payout reads, counterfactual `Branch`, and `fit_payouts` gradient descent.

use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::{Mag, PosMag, PosQ, Sign, Q};
use exact::schema::{BookExtent, BookLevel, FixBasis, Param, ParamValue, Side};
use exact::unit::{Denominator, Dimension, UnitSpec};
use latent::{Branch, Latent, LatentState, Paid, Payout, PayoutLesson, Refused, Subject};
use view::{Event, Stamp, View};

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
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
    };

    // Order A then B
    let mut v1 = View::new();
    let mut s1 = LatentState::new();
    step_both(&model, &mut v1, &mut s1, 0, stamp(1000), "f1", std::slice::from_ref(&ev_a));
    step_both(&model, &mut v1, &mut s1, 1, stamp(2000), "f1", std::slice::from_ref(&ev_b));

    // Order B then A
    let mut v2 = View::new();
    let mut s2 = LatentState::new();
    step_both(&model, &mut v2, &mut s2, 0, stamp(2000), "f1", std::slice::from_ref(&ev_b));
    step_both(&model, &mut v2, &mut s2, 1, stamp(1000), "f1", std::slice::from_ref(&ev_a));

    // Both in one batch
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
}

#[test]
fn book_levels_are_order_invariant_and_names_are_equivariant_and_units_are_scale_invariant() {
    let model = Latent::new(11);
    let l1 = Agreement::of(Scoped::of(b"venue", b"NAME_ONE"));
    let l2 = Agreement::of(Scoped::of(b"other_venue", b"COMPLETELY_DIFFERENT_LONG_CODE"));

    let b1 = BookLevel {
        price: q(40, 100),
        qty: Q::from_u64(5),
    };
    let b2 = BookLevel {
        price: q(41, 100),
        qty: Q::from_u64(9),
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
        &[Event::BookSnapshot {
            origin: "v1".to_owned(),
            listing: l1.clone(),
            extent: BookExtent::Full,
            bids: vec![b1.clone(), b2.clone()],
            asks: vec![],
            sequence: Some(1),
        }],
    );

    // Permuted bids + renamed listing & origin
    let mut v2 = View::new();
    let mut s2 = LatentState::new();
    step_both(
        &model,
        &mut v2,
        &mut s2,
        0,
        stamp(500),
        "flow_b",
        &[Event::BookSnapshot {
            origin: "v2".to_owned(),
            listing: l2.clone(),
            extent: BookExtent::Full,
            bids: vec![b2, b1],
            asks: vec![],
            sequence: Some(1),
        }],
    );

    assert_eq!(
        s1.subject(&Subject::Agreement(l1)).expect("l1").state(),
        s2.subject(&Subject::Agreement(l2)).expect("l2").state(),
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
        &[Event::Report {
            party: p.clone(),
            quantity: qty.clone(),
            period: String::new(),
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
        &[Event::Report {
            party: p.clone(),
            quantity: qty.clone(),
            period: String::new(),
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
fn owed_frame_widens_strictly_subjects_on_that_flow() {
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
        }],
    );
    let other_before = state
        .subject(&Subject::Agreement(other_flow.clone()))
        .expect("other")
        .state()
        .to_vec();
    view.advance(2, stamp(300));
    let stepped = model
        .step_owed(&mut state, &view, "flow-a")
        .expect("step owed");
    assert_eq!(stepped.widened, 1);
    assert_eq!(
        state
            .subject(&Subject::Agreement(on_flow))
            .expect("on")
            .owed(),
        1
    );
    assert_eq!(
        state
            .subject(&Subject::Agreement(other_flow.clone()))
            .expect("other")
            .owed(),
        0
    );
    assert_eq!(
        state
            .subject(&Subject::Agreement(other_flow))
            .expect("other")
            .state(),
        other_before.as_slice()
    );
}

#[test]
fn payout_read_cut_guard_branch_and_fit_payouts_work_end_to_end() {
    let model = Latent::new(42);
    let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-1"));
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
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"rules")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"underlying")),
                    value: ParamValue::Quantity {
                        quantity: idx.clone(),
                    },
                }],
                legs: vec![],
            },
            Event::Report {
                party: party.clone(),
                quantity: idx.clone(),
                period: String::new(),
                value: Q::from_u64(100_000),
                unit: unit_usd(),
                valid_at: None,
            },
        ],
    );

    let q_now = Payout {
        listing: listing.clone(),
        whole: PosQ::one(),
        branch: None,
    };
    let issued = model
        .issue_payout(&state, &view, &q_now)
        .expect("issue payout");
    let sum = issued
        .reading
        .answer
        .paid(Paid::Nothing)
        .add(&issued.reading.answer.paid(Paid::Part))
        .add(&issued.reading.answer.paid(Paid::Whole));
    assert!(sum == Q::one(), "exact probabilities must sum to 1");
    assert_eq!(issued.reading.evidence.fused.len(), 2);

    // Branch counterfactual moves reporter without mutating live state.
    let before_reporter = state
        .subject(&Subject::Reported {
            party: party.clone(),
            quantity: idx.clone(),
        })
        .expect("reporter")
        .state()
        .to_vec();
    let q_branch = Payout {
        listing: listing.clone(),
        whole: PosQ::one(),
        branch: Some(Branch {
            quantity: idx.clone(),
            ratio: PosQ::whole(PosMag::from_u64(2).expect("2")),
            after_ns: Mag::from_u64(60_000_000_000),
        }),
    };
    let branched = model.payout(&state, &view, &q_branch).expect("branch read");
    assert_eq!(branched.evidence.branched.len(), 1);
    assert_eq!(
        state
            .subject(&Subject::Reported {
                party,
                quantity: idx
            })
            .expect("reporter")
            .state(),
        before_reporter.as_slice()
    );

    // Behind-view guard refuses stale state.
    view.advance(5, stamp(2_000_000));
    assert!(matches!(
        model.payout(&state, &view, &q_now),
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
        fit.model.payout(&state, &view, &q_now),
        Err(Refused::WeightsAhead { .. })
    ));
}
