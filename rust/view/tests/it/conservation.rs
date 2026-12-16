//! Integration controls for the exact admission boundary. These are explicitly constructed
//! evidence states; real exchange arithmetic is exercised by exact/tests/conservation.rs.

use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{Occurrence, PostingTerm};
use exact::decimal::{read, Exponents};
use exact::funding::{Funded, FundingInvalid};
use exact::name::{Agreement, Asset, Party, Scoped, Source};
use exact::num::Q;
use view::{Folded, AccountFact, Event, PositionFact, RetainedSourceDocument, Stamp, View};

fn q(s: &str) -> Q {
    read(s.as_bytes(), Exponents::None).expect("exact decimal")
}
fn usd() -> Asset {
    Asset::of(Scoped::of(b"asset", b"USD"))
}
fn stamp() -> Stamp {
    Stamp {
        wall_ns: 1,
        monotonic_ns: 1,
    }
}
fn source() -> RetainedSourceDocument {
    RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"control", b"payment-term")),
        b"The signed payment instruction posts its instructed amount.".to_vec(),
    )
}
fn coverage_source() -> RetainedSourceDocument {
    RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"control", b"complete-account-statement")),
        b"Constructed control issuer statement: the declared cash and position inventory covers account inception through the explicitly bound keeper attestation. This fixture is not a venue statement.".to_vec(),
    )
}
fn fact(view: &mut Folded, value: AccountFact) {
    fact_at(view, 1, value);
}
fn fact_at(view: &mut Folded, cut: u64, value: AccountFact) {
    if let AccountFact::Occurrence { occurrence } = &value {
        view.apply(cut, stamp(), &coverage_source().into_event());
        view.apply(
            cut,
            stamp(),
            &Event::AccountEvidence {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                fact: AccountFact::OccurrenceSource {
                    occurrence_id: occurrence.id,
                    source: coverage_source().version().clone(),
                    record_id: format!("control-occurrence:{}", occurrence.id),
                },
            },
        );
    }
    view.apply(
        cut,
        stamp(),
        &Event::AccountEvidence {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            fact: value,
        },
    );
}
fn position_fact(view: &mut Folded, cut: u64, value: PositionFact) {
    if let PositionFact::Occurrence { occurrence } = &value {
        view.apply(cut, stamp(), &coverage_source().into_event());
        view.apply(
            cut,
            stamp(),
            &Event::PositionEvidence {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                fact: PositionFact::OccurrenceSource {
                    occurrence_id: occurrence.id,
                    source: coverage_source().version().clone(),
                    record_id: format!("control-occurrence:{}", occurrence.id),
                },
            },
        );
    }
    view.apply(
        cut,
        stamp(),
        &Event::PositionEvidence {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            fact: value,
        },
    );
}
fn balance(view: &mut Folded, amount: Q) {
    balance_at(view, 1, amount);
}
fn balance_at(view: &mut Folded, cut: u64, amount: Q) {
    view.apply(cut, stamp(), &coverage_source().into_event());
    fact_at(
        view,
        cut,
        AccountFact::AttestationSource {
            source: coverage_source().version().clone(),
        },
    );
    view.apply(
        cut,
        stamp(),
        &Event::BalanceAttested {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            total_cash: Some(amount.clone()),
            available: Some(amount),
            hold: Some(Q::zero()),
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        },
    );
}
fn posting(view: &mut Folded, id: &str, occurrence_id: u64, amount: Q, order: Option<&str>) {
    posting_at(view, 1, id, occurrence_id, amount, order);
}
fn posting_at(
    view: &mut Folded,
    cut: u64,
    id: &str,
    occurrence_id: u64,
    amount: Q,
    order: Option<&str>,
) {
    fact_at(
        view,
        cut,
        AccountFact::Occurrence {
            occurrence: Occurrence {
                id: occurrence_id,
                inputs: vec![amount.clone()],
            },
        },
    );
    view.apply(
        cut,
        stamp(),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: id.to_owned(),
            amount,
            kind: "payment".to_owned(),
            effective_at: None,
            order: None,
        },
    );
    fact_at(
        view,
        cut,
        AccountFact::PostingCause {
            posting_id: id.to_owned(),
            occurrence_id,
            term_id: 1,
            order_id: order.map(str::to_owned),
        },
    );
}
/// `posting_at`, booked at `booked_ns` on the venue's clock.
fn posting_booked(view: &mut Folded, cut: u64, id: &str, occurrence_id: u64, amount: Q, booked_ns: u64) {
    fact_at(
        view,
        cut,
        AccountFact::Occurrence {
            occurrence: Occurrence {
                id: occurrence_id,
                inputs: vec![amount.clone()],
            },
        },
    );
    view.apply(
        cut,
        stamp(),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: id.to_owned(),
            amount,
            kind: "payment".to_owned(),
            effective_at: Some(view::terms::utc_from_wall_ns(booked_ns)),
            order: None,
        },
    );
    fact_at(
        view,
        cut,
        AccountFact::PostingCause {
            posting_id: id.to_owned(),
            occurrence_id,
            term_id: 1,
            order_id: None,
        },
    );
}
fn account_with_source(retain_body: bool) -> Folded {
    let mut view = view::Folded::default();
    // Custody of the control origin begins here: its trading inception (ACCEPTANCE B2).
    view.apply(
        0,
        stamp(),
        &Event::WordStated {
            acting: vec!["control".to_owned()],
        },
    );
    let document = source();
    let source = document.version().clone();
    if retain_body {
        view.apply(0, stamp(), &document.into_event());
    } else {
        view.apply(
            0,
            stamp(),
            &Event::SourceServed {
                source: source.source.clone(),
                digest: source.digest.clone(),
                version_tag: None,
                published_at: None,
                effective_at: None,
                supersedes: None,
                content_type: None,
                body: None,
                body_len: None,
                body_stored: false,
            },
        );
    }
    fact(
        &mut view,
        AccountFact::PostingTerm {
            term: PostingTerm {
                id: 1,
                input_count: 1,
                expression: ScalarExpr::Input { name: 0 },
            },
            source,
        },
    );
    position_fact(
        &mut view,
        1,
        PositionFact::Inventory {
            attestations: vec![],
        },
    );
    posting(&mut view, "deposit", 1, q("10"), None);
    balance(&mut view, q("10"));
    view
}
fn admitted_account() -> Folded {
    account_with_source(true)
}

#[test]
fn source_bytes_are_required_for_a_posting_after_the_opening_and_old_versions_stay_retained() {
    // A posting after the opening is held to its term, which needs its source's bytes.
    let mut unretained = account_with_source(false);
    measured_clock(&mut unretained, 2, T0);
    posting_booked(&mut unretained, 3, "payment-after", 2, q("1"), T0 + SECOND);
    assert!(matches!(
        unretained.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
        }
    ));
    let mut view = admitted_account();
    measured_clock(&mut view, 2, T0);
    posting_booked(&mut view, 3, "payment-after", 2, q("1"), T0 + SECOND);
    balance_at(&mut view, 4, q("11"));
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    // An amended document later governs new instructions; the recorded occurrence keeps the
    // version retained when it was recorded.
    let updated = RetainedSourceDocument::from_bytes(
        source().version().source.clone(),
        b"A subsequently amended payment term, effective only for new instructions.".to_vec(),
    );
    view.apply(5, stamp(), &updated.into_event());
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    assert_eq!(
        view.opening(view.account("control", "account", &usd()).expect("cash account")),
        Some(1),
        "a later balance is not the opening"
    );
}

#[test]
fn distinct_keeper_ids_cannot_post_one_term_on_one_occurrence_twice() {
    let mut view = admitted_account();
    measured_clock(&mut view, 2, T0);
    posting_booked(&mut view, 3, "payment", 2, q("10"), T0 + SECOND);
    posting_booked(&mut view, 4, "duplicate-payment", 2, q("10"), T0 + 2 * SECOND);
    balance_at(&mut view, 5, q("30"));
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePosting
        }
    ));
}

#[test]
fn clearing_parent_index_tracks_unique_backers_across_wallets_and_origins() {
    let mut fold = admitted_account();
    let eur = Asset::of(Scoped::of(b"asset", b"EUR"));
    for (cut, parent, asset, target) in [
        (2, "account", usd(), "control"),
        (3, "account", eur, "control"),
        (4, "foreign", usd(), "other"),
        (5, "second", usd(), "control"),
    ] {
        fold.apply(cut, stamp(), &Event::AccountEvidence {
            origin: "control".into(), account: parent.into(), asset,
            fact: AccountFact::Recourse {
                origin: target.into(), account: "child".into(), asset: usd(),
            },
        });
        let parents: Vec<_> = fold.clearing_parents("control", "child").collect();
        if cut < 5 {
            assert_eq!(parents, ["account"]);
        } else {
            assert_eq!(parents, ["account", "second"]);
        }
        assert!(fold.clearing_parents("other", "child").next().is_none());
    }
}

#[test]
fn warm_funding_matches_a_fresh_checkpoint_through_pending_and_durable_intent() {
    use view::encoding::{decode_all, Encoded};
    let mut fold = admitted_account();
    let assert_cold = |view: &View| {
        let mut bytes = Vec::new();
        view.encode(&mut bytes);
        let cold: View = decode_all(&bytes).unwrap();
        for amount in ["0", "3", "7", "10", "11"] {
            let debit = q(amount);
            assert!(cold.check_funded("control", "account", &usd(), &debit)
                == view.check_funded("control", "account", &usd(), &debit));
        }
    };
    assert_cold(&fold.view);
    let unit = usd();
    let before = fold.view.funding_revision("control", "account").unwrap();
    assert!(fold.view.funding_revision("control", "missing").is_none());
    let snapshot = fold.view.clone();
    let independent = snapshot.funding_revision("control", "account").unwrap();
    let held = q("3");
    let pending = fold.check_funded_with_pending("control", "account", &unit, &q("7"),
        std::iter::once(("control", "account", &unit, &held)));
    assert!(matches!(&pending, Funded::Admits { left } if left.is_zero()));
    assert_cold(&fold.view);
    assert!(before.current());
    fold.apply(2, stamp(), &Event::OrderSubmitted {
        client_order_id: "one".into(), origin: "control".into(), account: "account".into(),
        asset: unit.clone(), worst_debit: held.clone(), worst_loss: held,
        order_intent: None, listing: None, body_sha256: None, body_bytes: 0,
        governing_term_sources: Vec::new(),
    });
    assert!(!before.current());
    assert!(independent.current());
    drop(snapshot);
    assert!(!independent.current());
    let reserved = fold.view.funding_revision("control", "account").unwrap();
    assert!(reserved.current());
    assert!(pending == fold.check_funded("control", "account", &unit, &q("7")));
    assert_cold(&fold.view);
    fold.apply(3, stamp(), &Event::Maintenance { origin: "control".into(), active: true });
    assert!(!reserved.current());
    assert!(matches!(fold.check_funded("control", "account", &unit, &q("1")), Funded::Invalid { .. }));
    assert_cold(&fold.view);
}

#[test]
fn closure_is_retained_until_reconciliation_and_never_omits_a_linked_posting() {
    let mut view = admitted_account();
    let pool = ("control".to_owned(), "account".to_owned(), view::scoped_key(usd().id()));
    assert!(view.reserved_debit(&pool).is_zero());
    view.apply(
        2,
        stamp(),
        &Event::OrderSubmitted {
            client_order_id: "order".to_owned(),
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            worst_debit: q("2.61"),
            worst_loss: q("2.61"),
            order_intent: None,
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        },
    );
    assert!(matches!(view.check_funded("control", "account", &usd(), &q("7.39")),
        Funded::Admits { left } if left.is_zero()));
    assert!(view.reserved_debit(&pool) == q("2.61"));
    posting(&mut view, "principal", 2, q("-2.58"), Some("order"));
    posting(&mut view, "fee", 3, q("-0.03"), Some("order"));
    fact(
        &mut view,
        AccountFact::OrderPostingClosure {
            client_order_id: "order".to_owned(),
            posting_ids: vec!["principal".to_owned()],
            remaining_debit: Q::zero(),
        },
    );
    balance(&mut view, q("7.39"));
    assert_eq!(
        view.open_reserves().len(),
        1,
        "omitting a linked fee cannot release capacity"
    );
    fact(
        &mut view,
        AccountFact::OrderPostingClosure {
            client_order_id: "order".to_owned(),
            posting_ids: vec!["principal".to_owned(), "fee".to_owned()],
            remaining_debit: Q::zero(),
        },
    );
    assert_eq!(view.open_reserves().len(), 0);
    assert!(view.reserved_debit(&pool).is_zero());
    assert!(
        matches!(view.check_funded("control", "account", &usd(), &q("7.39")),
        Funded::Admits { left } if left.is_zero())
    );

    // A correction after closure reopens the debit even after a checkpoint.
    use view::encoding::{decode_all, Encoded};
    let mut bytes = Vec::new();
    view.view.encode(&mut bytes);
    view.view = decode_all(&bytes).expect("restore custody");
    assert!(matches!(view.check_funded("control", "account", &usd(), &q("7.39")),
        Funded::Admits { left } if left.is_zero()));
    posting(&mut view, "rebate", 4, q("0.01"), Some("order"));
    balance(&mut view, q("7.40"));
    let key = ("control".to_owned(), "account".to_owned(), "order".to_owned());
    assert!(view.open_reserves()[&key].worst_debit == q("2.61"));
    assert!(view.reserved_debit(&pool) == q("2.61"));
    fact(&mut view, AccountFact::OrderPostingClosure {
        client_order_id: "order".to_owned(),
        posting_ids: vec!["principal".into(), "fee".into(), "rebate".into()],
        remaining_debit: q("0.01"),
    });
    assert!(view.open_reserves()[&key].worst_debit == q("0.01"));
    assert!(view.reserved_debit(&pool) == q("0.01"));
    assert!(matches!(view.check_funded("control", "account", &usd(), &q("7.39")),
        Funded::Admits { left } if left.is_zero()));

}

#[test]
fn a_refuted_continuation_transition_halts_affected_admission_without_releasing_reserve() {
    let mut view = admitted_account();
    view.apply(
        2,
        stamp(),
        &Event::OrderSubmitted {
            client_order_id: "underreserved".to_owned(),
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            worst_debit: q("2.60"),
            worst_loss: q("2.60"),
            order_intent: None,
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        },
    );
    posting(&mut view, "principal", 2, q("-2.58"), Some("underreserved"));
    posting(&mut view, "fee", 3, q("-0.03"), Some("underreserved"));
    balance(&mut view, q("7.39"));
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    fact(
        &mut view,
        AccountFact::OrderPostingClosure {
            client_order_id: "underreserved".to_owned(),
            posting_ids: vec!["principal".to_owned(), "fee".to_owned()],
            remaining_debit: Q::zero(),
        },
    );
    assert_eq!(view.open_reserves().len(), 1);
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::AccountConflict
        }
    ));
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Invalid {
            reason: FundingInvalid::ConservationRefused
        }
    ));
}

// Controls for the conservation law from trading inception (ACCEPTANCE B2): custody of an origin
// begins at the first word naming it; the account opens at the venue's first statement after
// that; every later statement is the opening plus every posting since; nothing before the
// opening is a condition.

const T0: u64 = 1_797_200_000_000_000_000;
const SECOND: u64 = 1_000_000_000;

fn at(wall_ns: u64) -> Stamp {
    Stamp {
        wall_ns,
        monotonic_ns: wall_ns,
    }
}
fn custody(view: &mut Folded, cut: u64, wall_ns: u64) {
    view.apply(
        cut,
        at(wall_ns),
        &Event::WordStated {
            acting: vec!["control".to_owned()],
        },
    );
}
/// A time authority measured this desk's clock at offset zero within one millisecond.
fn measured_clock(view: &mut Folded, cut: u64, wall_ns: u64) {
    view.apply(
        cut,
        at(wall_ns),
        &Event::ClockReading {
            authority: Party::of(Scoped::of(b"party", b"control-time")),
            server_utc: view::terms::utc_from_wall_ns(wall_ns),
            offset_ns: Some(0),
            uncertainty_ns: Some(1_000_000),
        },
    );
}
fn stated(view: &mut Folded, cut: u64, wall_ns: u64, total: &str) {
    view.apply(
        cut,
        at(wall_ns),
        &Event::BalanceAttested {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            total_cash: Some(q(total)),
            available: Some(q(total)),
            hold: Some(Q::zero()),
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        },
    );
}
fn booked(view: &mut Folded, cut: u64, wall_ns: u64, id: &str, amount: &str, booked_ns: Option<u64>) {
    view.apply(
        cut,
        at(wall_ns),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: id.to_owned(),
            amount: q(amount),
            kind: "payment".to_owned(),
            effective_at: booked_ns.map(view::terms::utc_from_wall_ns),
            order: None,
        },
    );
}
fn opening(view: &View) -> Option<u64> {
    view.opening(view.account("control", "account", &usd()).expect("cash ledger"))
}
fn opening_cash(view: &View) -> Verdict<Q> {
    view.check_opening_cash(view.account("control", "account", &usd()).expect("cash ledger"))
}
fn pending(verdict: &Verdict<Q>) -> bool {
    matches!(
        verdict,
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    )
}

/// The account opens at the first statement received after the word that names its origin; a
/// statement before it opens nothing. History delivered after the opening but booked before
/// custody began, by the measured clock, is within it. Activity booked after the opening's
/// receipt explains each later total, and a total it does not explain leaves the account
/// pending, never refuted.
#[test]
fn the_account_opens_at_the_first_statement_after_custody_and_each_later_total_is_explained() {
    let mut view = view::Folded::default();
    measured_clock(&mut view, 1, T0);
    stated(&mut view, 2, T0 + SECOND, "7");
    assert_eq!(opening(&view), None, "no word names the origin");
    custody(&mut view, 3, T0 + 2 * SECOND);
    assert_eq!(opening(&view), None, "the only statement is from before custody");
    assert!(pending(&opening_cash(&view)));
    stated(&mut view, 4, T0 + 3 * SECOND, "10");
    assert_eq!(opening(&view), Some(4));
    assert!(matches!(opening_cash(&view), Verdict::Established { .. }));
    // A deposit from before custody, delivered now: within the opening, not a change.
    booked(&mut view, 5, T0 + 4 * SECOND, "old-deposit", "10", Some(T0 - 3600 * SECOND));
    // A fee booked after the opening was received: a change of the account.
    booked(&mut view, 6, T0 + 5 * SECOND, "fee", "-2", Some(T0 + 5 * SECOND));
    assert_eq!(opening(&view), Some(4));
    stated(&mut view, 7, T0 + 6 * SECOND, "8");
    assert!(matches!(opening_cash(&view), Verdict::Established { checked } if checked == q("8")));
    // A total that the postings since do not explain.
    stated(&mut view, 8, T0 + 7 * SECOND, "7");
    assert!(pending(&opening_cash(&view)));
}

/// A posting booked between custody's start and the opening's receipt, by the measured clock, may
/// or may not be in the opening, so it is placed on neither side: the account opens at the next
/// statement, received after it. A posting with no booking instant is placed only by receipt.
#[test]
fn a_posting_nothing_places_moves_the_opening_to_the_next_statement() {
    let mut view = view::Folded::default();
    measured_clock(&mut view, 1, T0);
    custody(&mut view, 2, T0 + 2 * SECOND);
    stated(&mut view, 3, T0 + 3 * SECOND, "10");
    assert_eq!(opening(&view), Some(3));
    booked(&mut view, 4, T0 + 4 * SECOND, "between", "-1", Some(T0 + 2 * SECOND + SECOND / 2));
    assert_eq!(opening(&view), None);
    stated(&mut view, 5, T0 + 5 * SECOND, "9");
    assert_eq!(opening(&view), Some(5));
    assert!(matches!(opening_cash(&view), Verdict::Established { .. }));
    // With no measured clock, a posting received after a statement states nothing of its side.
    let mut unmeasured = view::Folded::default();
    custody(&mut unmeasured, 1, T0);
    stated(&mut unmeasured, 2, T0 + SECOND, "10");
    booked(&mut unmeasured, 3, T0 + 2 * SECOND, "late", "10", Some(T0 - 3600 * SECOND));
    assert_eq!(opening(&unmeasured), None);
    stated(&mut unmeasured, 4, T0 + 3 * SECOND, "10");
    assert_eq!(opening(&unmeasured), Some(4));
}

/// Nothing before the opening is a condition: a posting with no governing term that is within the
/// opening leaves the account conserved, and the same posting after it refuses the account.
#[test]
fn a_posting_within_the_opening_is_no_condition_and_one_after_it_is_held_to_its_term() {
    let mut view = admitted_account();
    view.apply(
        2,
        at(T0),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: "termless".to_owned(),
            amount: q("1"),
            kind: "payment".to_owned(),
            effective_at: None,
            order: None,
        },
    );
    balance_at(&mut view, 3, q("11"));
    // The opening is cut 1; "termless" arrived after it with no booking instant, so the account
    // opens at cut 3, which it precedes: within the opening, no condition.
    assert_eq!(opening(&view), Some(3));
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    // The same posting by a desk order is placed after the opening and held to its term.
    let mut own = admitted_account();
    for (cut, event) in [
        (
            2,
            Event::OrderSubmitted {
                client_order_id: "desk-1".to_owned(),
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                worst_debit: q("1"),
                worst_loss: q("1"),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        ),
        (
            3,
            Event::OrderDispatched {
                client_order_id: "desk-1".to_owned(),
                origin: "control".to_owned(),
                account: "account".to_owned(),
                outcome: view::DispatchOutcome::Accepted,
            },
        ),
        (
            4,
            Event::OrderState {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                listing: Agreement::of(Scoped::of(b"control", b"listing")),
                order_id: "venue-1".to_owned(),
                client_order_id: "desk-1".to_owned(),
                side: exact::schema::Side::Buy,
                intent: view::OrderIntent::BuyLong,
                limit: q("1"),
                qty: q("1"),
                filled: Some(q("1")),
                terminal: true,
                status: "executed".to_owned(),
            },
        ),
    ] {
        own.apply(cut, at(T0), &event);
    }
    own.apply(
        5,
        at(T0),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: "desk-fill".to_owned(),
            amount: q("-1"),
            kind: "payment".to_owned(),
            effective_at: None,
            order: None,
        },
    );
    fact_at(
        &mut own,
        5,
        AccountFact::PostingCause {
            posting_id: "desk-fill".to_owned(),
            occurrence_id: 77,
            term_id: 1,
            order_id: Some("venue-1".to_owned()),
        },
    );
    assert_eq!(opening(&own), Some(1), "the desk's own posting is after the opening");
    assert!(matches!(
        own.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
        }
    ));
}

/// A run boundary drops a process's sessions, not the account's statements: what an account
/// opened at and what it funds are the same after a restart as before it.
#[test]
fn a_restart_keeps_the_opening_and_what_it_funds() {
    let mut view = admitted_account();
    let before = view.check_funded("control", "account", &usd(), &q("1"));
    assert!(matches!(before, Funded::Admits { .. }));
    let cut = view.cut_u64();
    view.apply_op(cut, Stamp { wall_ns: 0, monotonic_ns: 0 }, &view::Op::RetireSessionBooks);
    let after = view.check_funded("control", "account", &usd(), &q("1"));
    assert!(before == after);
    assert_eq!(opening(&view), Some(1));
}


/// Positions open at the first complete inventory received since custody began; an inventory
/// from before opens nothing. A later inventory that states the opening's quantities is
/// explained; one that changes with no position posting since is pending.
#[test]
fn positions_open_at_the_first_inventory_after_custody_and_each_later_one_is_explained() {
    let listing = Agreement::of(Scoped::of(b"control", b"native-position"));
    let inventory = |view: &mut Folded, cut: u64, quantity: &str| {
        position_fact(
            view,
            cut,
            PositionFact::Attestation {
                listing: listing.clone(),
                quantity: q(quantity),
            },
        );
        position_fact(
            view,
            cut,
            PositionFact::Inventory {
                attestations: vec![(listing.clone(), cut)],
            },
        );
    };
    let mut view = view::Folded::default();
    inventory(&mut view, 1, "2");
    custody(&mut view, 2, T0);
    assert!(pending(&view.check_account_positions("control", "account")));
    inventory(&mut view, 3, "3");
    assert!(matches!(
        view.check_account_positions("control", "account"),
        Verdict::Established { .. }
    ));
    inventory(&mut view, 4, "3");
    assert!(matches!(
        view.check_account_positions("control", "account"),
        Verdict::Established { .. }
    ));
    inventory(&mut view, 5, "4");
    assert!(pending(&view.check_account_positions("control", "account")));
}

/// Post-opening posting terms, occurrence sources, and application-key uniqueness step
/// incrementally inside `CashLaw` without re-deriving over the whole ledger, and a duplicate
/// `(occurrence_id, term_id)` is refused immediately in `O(1)` while matching full derivation
/// after every event.
#[test]
fn post_opening_terms_and_uniqueness_step_incrementally_without_re_deriving() {
    let mut view = admitted_account();
    let doc = source();
    let doc_ver = doc.version().clone();
    view.apply(2, stamp(), &doc.into_event());
    let term = PostingTerm {
        id: 700,
        input_count: 1,
        expression: ScalarExpr::Input { name: 0 },
    };
    fact_at(
        &mut view,
        3,
        AccountFact::PostingTerm {
            term: term.clone(),
            source: doc_ver,
        },
    );
    measured_clock(&mut view, 4, T0);
    let derived_before = view
        .account("control", "account", &usd())
        .expect("ledger")
        .law
        .derived;

    let mut running = q("10");
    let mut cut = 10u64;
    for i in 1u64..=25 {
        let pid = format!("post-{i}");
        let delta = q("1");
        running = running.add(&delta);
        // Posting arrives BEFORE its cause & occurrence (initially term_failed = true).
        view.apply(
            cut,
            stamp(),
            &Event::CashPosting {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                posting_id: pid.clone(),
                amount: delta.clone(),
                kind: "credit".to_owned(),
                effective_at: Some(view::terms::utc_from_wall_ns(T0 + SECOND * i)),
                order: None,
            },
        );
        balance_at(&mut view, cut + 1, running.clone());
        assert!(view.check_laws().is_ok());
        assert!(matches!(
            view.check_pool_conservation("control", "account", &usd()),
            Verdict::Rejected {
                reason: RejectReason::PostingTermMissing
            }
        ));
        // Now PostingCause arrives, followed by Occurrence + OccurrenceSource: transitions to
        // Established via stepped refresh with zero CashLaw re-derivations.
        fact_at(
            &mut view,
            cut + 2,
            AccountFact::PostingCause {
                posting_id: pid,
                occurrence_id: 1_000 + i,
                term_id: term.id,
                order_id: None,
            },
        );
        assert!(view.check_laws().is_ok());
        fact_at(
            &mut view,
            cut + 3,
            AccountFact::Occurrence {
                occurrence: Occurrence {
                    id: 1_000 + i,
                    inputs: vec![delta],
                },
            },
        );
        assert!(view.check_laws().is_ok());
        assert!(matches!(
            view.check_pool_conservation("control", "account", &usd()),
            Verdict::Established { .. }
        ));
        cut += 10;
    }
    let derived_after = view
        .account("control", "account", &usd())
        .expect("ledger")
        .law
        .derived;
    assert_eq!(
        derived_after, derived_before,
        "25 post-opening postings + causes + occurrences must step with zero full derivations"
    );

    // Adversarial: a second distinct posting reusing `(occurrence_id=1001, term_id=700)` trips
    // `DuplicatePosting` immediately in O(1) and matches `CashLaw::derive`.
    running = running.add(&q("1"));
    view.apply(
        cut,
        stamp(),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: "dup-post".to_owned(),
            amount: q("1"),
            kind: "credit".to_owned(),
            effective_at: Some(view::terms::utc_from_wall_ns(T0 + SECOND * 30)),
            order: None,
        },
    );
    balance_at(&mut view, cut + 1, running);
    fact_at(
        &mut view,
        cut + 2,
        AccountFact::PostingCause {
            posting_id: "dup-post".to_owned(),
            occurrence_id: 1_001,
            term_id: term.id,
            order_id: None,
        },
    );
    assert!(view.check_laws().is_ok());
    assert!(matches!(
        view.check_pool_conservation("control", "account", &usd()),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePosting
        }
    ));
}

/// Held-order edge cases (ACCEPTANCE B2/C3):
/// 1. A manual/external open order with empty `client_order_id` is adopted under `held:<order_id>`,
///    reduces spendable funds, excludes self-depth, and releases cleanly on terminal cancel.
/// 2. A held order partially filled before adoption (`qty=10, adopted_filled=4`, with its
///    pre-adoption fill at `cut <= sent`) passes `check_account_fills`, releases cleanly when its
///    remaining 6 contracts are canceled (`terminal=true, filled=4`), and stays held if an
///    unreconciled 5th contract fills (`filled=5 > adopted_filled=4`).
#[test]
fn held_orders_with_empty_client_id_and_pre_adoption_partial_fills_hold_and_release_cleanly() {
    let listing = Agreement::of(Scoped::of(b"control", b"held-market"));

    // Case 1: manual order with empty client_order_id.
    let mut manual = admitted_account();
    let eur = Asset::of(Scoped::of(b"asset", b"EUR"));
    manual.apply(1, stamp(), &Event::AccountEvidence {
        origin: "control".into(), account: "account".into(), asset: eur.clone(),
        fact: AccountFact::AttestationSource { source: coverage_source().version().clone() },
    });
    manual.apply(1, stamp(), &Event::BalanceAttested {
        origin: "control".into(), account: "account".into(), asset: eur.clone(),
        total_cash: Some(q("5")), available: Some(q("5")), hold: Some(Q::zero()),
        net_liquidation: None, as_of: None, includes: None, params: Vec::new(),
    });
    assert!(manual.funding_component("control", "account", &eur).is_ok());
    let manual_key = (
        "control".to_owned(),
        "account".to_owned(),
        view::held_order_client_key("manual-oid", ""),
    );
    manual.apply(
        2,
        stamp(),
        &Event::OrderState {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            listing: listing.clone(),
            order_id: "manual-oid".to_owned(),
            client_order_id: String::new(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: q("0.50"),
            qty: q("4"),
            filled: Some(q("0")),
            terminal: false,
            status: "open".to_owned(),
        },
    );
    fact_at(
        &mut manual,
        2,
        AccountFact::HeldOrder {
            client_order_id: manual_key.2.clone(),
            order_id: "manual-oid".to_owned(),
            order_intent: view::OrderIntent::BuyLong,
            listing: listing.clone(),
            qty: q("4"),
            adopted_filled: q("0"),
            limit: q("0.50"),
            worst_debit: q("2"),
            worst_loss: q("2"),
        },
    );
    assert!(manual.open_reserves().contains_key(&manual_key));
    // A sibling queried first cannot deny the covered wallet or borrow its proof.
    assert!(manual.funding_component("control", "account", &eur).is_err());
    assert!(manual.funding_component("control", "account", &usd()).is_ok());
    {
        use view::encoding::{decode_all, Encoded};
        let mut bytes = Vec::new();
        manual.view.encode(&mut bytes);
        let cold: View = decode_all(&bytes).unwrap();
        assert!(cold.funding_component("control", "account", &usd()).is_ok());
        assert!(cold.funding_component("control", "account", &eur).is_err());
    }
    assert!(manual.held_order(&manual_key));
    assert_eq!(
        manual.exchange_order_id_for("control", "account", &manual_key.2),
        Some("manual-oid".to_owned())
    );
    assert!(matches!(
        manual.check_funded("control", "account", &usd(), &q("0")),
        Funded::Admits { left } if left == q("8")
    ));
    assert_eq!(manual.resting_orders().len(), 1);
    assert!(manual.resting_orders()[0].quantity == q("4"));

    // Terminal cancel with zero fills + covering balance/inventory releases the manual held reserve.
    manual.apply(
        3,
        stamp(),
        &Event::OrderState {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            listing: listing.clone(),
            order_id: "manual-oid".to_owned(),
            client_order_id: String::new(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: q("0.50"),
            qty: q("4"),
            filled: Some(q("0")),
            terminal: true,
            status: "canceled".to_owned(),
        },
    );
    position_fact(
        &mut manual,
        4,
        PositionFact::Inventory {
            attestations: vec![],
        },
    );
    balance_at(&mut manual, 4, q("10"));
    assert!(manual.funding_component("control", "account", &eur).is_ok());
    assert!(
        !manual.open_reserves().contains_key(&manual_key),
        "manual empty-client-id held reserve must release on terminal cancel"
    );
    assert!(matches!(
        manual.check_funded("control", "account", &usd(), &q("0")),
        Funded::Admits { left } if left == q("10")
    ));

    // Case 2: partially filled before adoption (qty=10, filled=4, remaining=6, pre-adoption fill
    // recorded at cut 1 <= sent cut 2).
    let setup_partial = || {
        let mut v = admitted_account();
        v.apply(
            1,
            stamp(),
            &Event::Fill {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                listing: listing.clone(),
                order_id: "part-oid".to_owned(),
                trade_id: "pre-fill-1".to_owned(),
                side: exact::schema::Side::Buy,
                intent: view::OrderIntent::BuyLong,
                price: q("0.50"),
                qty: q("4"),
                fee: q("0"),
            },
        );
        v.apply(
            2,
            stamp(),
            &Event::OrderState {
                origin: "control".to_owned(),
                account: "account".to_owned(),
                asset: usd(),
                listing: listing.clone(),
                order_id: "part-oid".to_owned(),
                client_order_id: "part-cid".to_owned(),
                side: exact::schema::Side::Buy,
                intent: view::OrderIntent::BuyLong,
                limit: q("0.50"),
                qty: q("10"),
                filled: Some(q("4")),
                terminal: false,
                status: "open".to_owned(),
            },
        );
        fact_at(
            &mut v,
            2,
            AccountFact::HeldOrder {
                client_order_id: "part-cid".to_owned(),
                order_id: "part-oid".to_owned(),
                order_intent: view::OrderIntent::BuyLong,
                listing: listing.clone(),
                qty: q("10"),
                adopted_filled: q("4"),
                limit: q("0.50"),
                worst_debit: q("3"),
                worst_loss: q("3"),
            },
        );
        v
    };
    let part_key = ("control".to_owned(), "account".to_owned(), "part-cid".to_owned());

    // Positive: pre-adoption fill does not fail `check_account_fills`, and canceling the remaining
    // 6 (`terminal=true, filled=4 == adopted_filled`) releases the $3 reserve cleanly.
    let mut canceled = setup_partial();
    assert!(canceled.check_account_fills("control", "account").is_ok());
    assert!(canceled.open_reserves().contains_key(&part_key));
    assert!(canceled.resting_orders()[0].quantity == q("6"));
    canceled.apply(
        3,
        stamp(),
        &Event::OrderState {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            listing: listing.clone(),
            order_id: "part-oid".to_owned(),
            client_order_id: "part-cid".to_owned(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: q("0.50"),
            qty: q("10"),
            filled: Some(q("4")),
            terminal: true,
            status: "canceled".to_owned(),
        },
    );
    position_fact(
        &mut canceled,
        4,
        PositionFact::Inventory {
            attestations: vec![],
        },
    );
    balance_at(&mut canceled, 4, q("10"));
    assert!(
        !canceled.open_reserves().contains_key(&part_key),
        "partially-filled held order canceled with no new fills must release"
    );
    assert!(matches!(
        canceled.check_funded("control", "account", &usd(), &q("0")),
        Funded::Admits { left } if left == q("10")
    ));

    // Adversarial: if 1 additional contract filled before cancel (`filled=5 > adopted_filled=4`)
    // without reconciled cash/position closure, the reserve MUST stay open.
    let mut filled_more = setup_partial();
    filled_more.apply(
        3,
        stamp(),
        &Event::OrderState {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            listing,
            order_id: "part-oid".to_owned(),
            client_order_id: "part-cid".to_owned(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: q("0.50"),
            qty: q("10"),
            filled: Some(q("5")),
            terminal: true,
            status: "canceled".to_owned(),
        },
    );
    position_fact(
        &mut filled_more,
        4,
        PositionFact::Inventory {
            attestations: vec![],
        },
    );
    balance_at(&mut filled_more, 4, q("10"));
    assert!(
        filled_more.open_reserves().contains_key(&part_key),
        "held order with an unreconciled fill after adoption MUST NOT release"
    );
}

#[test]
fn order_evidence_withdraws_only_the_connected_funding_proof() {
    use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
    // The client ID, native ID, market and quote size are the anonymized
    // Coinbase order history. Construct a WAL and linked backer around it.
    let tape = include_str!("../../../../rows/evidence/fixtures/coinbase/account/usd_order_settlement.json");
    let order = tape.split_once("\"orders\": [").unwrap().1.split_once("\"attached_order_id\"").unwrap().0;
    let field = |name: &str| {
        order.split_once(&format!("\"{name}\": \"")).unwrap().1.split_once('"').unwrap().0
    };
    let key = ("coinbase".to_owned(), field("user_id").to_owned(), field("client_order_id").to_owned());
    let debit = q(field("quote_size"));
    assert!(debit == q(field("filled_value")).add(&q(field("total_fees"))));
    let request = RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"control", b"submission")), order.as_bytes().to_vec(),
    );
    let reply = RetainedSourceDocument::from_bytes(
        Source::of(Scoped::of(b"control", b"history")), tape.as_bytes().to_vec(),
    );
    let mut fold = admitted_account();
    fold.apply(2, stamp(), &Event::AccountEvidence {
        origin: key.0.clone(), account: "backer".into(), asset: usd(),
        fact: AccountFact::Recourse { origin: key.0.clone(), account: key.1.clone(), asset: usd() },
    });
    fold.apply(2, stamp(), &Event::BalanceAttested {
        origin: key.0.clone(), account: key.1.clone(), asset: usd(),
        total_cash: Some(debit.clone()), available: Some(debit.clone()), hold: Some(Q::zero()),
        net_liquidation: None, as_of: None, includes: None, params: Vec::new(),
    });
    let independent = fold.funding_revision("control", "account").unwrap();
    let unrelated = Arc::new(AtomicBool::new(false));
    independent.on_invalidate(&unrelated);
    let check = |view: &View| {
        assert!(independent.current() && !unrelated.load(Ordering::Acquire));
        assert!(matches!(view.check_funded("control", "account", &usd(), &q("10")),
            Funded::Admits { left } if left.is_zero()));
        view.funding_revision(&key.0, "backer").unwrap()
    };
    let before = check(&fold);
    let dirty = Arc::new(AtomicBool::new(false));
    before.on_invalidate(&dirty);
    assert!(!dirty.load(Ordering::Acquire));
    fold.apply(3, stamp(), &Event::OrderSubmitted {
        origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
        asset: usd(), worst_debit: debit.clone(), worst_loss: debit,
        listing: Some(Agreement::of(Scoped::of(key.0.as_bytes(), field("product_id").as_bytes()))),
        order_intent: Some(view::OrderIntent::BuyLong),
        body_sha256: Some(request.version().digest.clone()),
        body_bytes: u64::try_from(order.len()).unwrap(), governing_term_sources: Vec::new(),
    });
    assert!(!before.current() && dirty.swap(false, Ordering::AcqRel));
    before.on_invalidate(&dirty);
    assert!(dirty.swap(false, Ordering::AcqRel));
    let submitted = check(&fold);
    // Exercise the separate limit receipt with the recorded execution coordinates.
    fold.view.record_order_limit(key.clone(), 3, q(field("filled_size")), q(field("average_filled_price"))).unwrap();
    assert!(!submitted.current());
    let limited = check(&fold);
    fold.view.record_submission_rights(key.clone(), view::liquidity::RecordedLiquidityReservation {
        cut: 3, solicitation: None, uses: Vec::new(),
    }, Vec::new()).unwrap();
    assert!(!limited.current());
    let reserved = check(&fold);
    fold.apply(4, stamp(), &Event::OrderDispatched {
        origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
        outcome: view::DispatchOutcome::Accepted,
    });
    assert!(!reserved.current());
    let sent = check(&fold);
    fold.view.bind_entry(key.clone(), field("order_id"), request.version().clone(), reply.version().clone(), 5).unwrap();
    assert!(!sent.current());

    // Assign session-local cancellation coordinates to the recorded native ID.
    // Neither duplicate addresses nor an address naming two orders can be used.
    for (i, (client, address, native)) in [
        ("1", "11", field("order_id")), ("2", "22", field("order_id")),
        ("3", "33", field("order_id")), ("2", "23", field("order_id")), ("3", "33", "other"),
    ].into_iter().enumerate() {
        let proof = check(&fold);
        proof.on_invalidate(&dirty);
        fold.apply(6 + u64::try_from(i).unwrap(), stamp(), &Event::AccountEvidence {
            origin: key.0.clone(), account: key.1.clone(), asset: usd(),
            fact: AccountFact::OrderAddress {
                order_id: native.into(), api_client: client.into(), address: address.into(),
            },
        });
        assert!(!proof.current() && dirty.swap(false, Ordering::AcqRel));
        let map = fold.cancellation_addresses(&key.0, &key.1, &key.2);
        assert_eq!(map, fold.cancellation_addresses(&key.0, &key.1, field("order_id")));
        for id in ["1", "2", "3", "4"] {
            assert_eq!(map.get(id).map(String::as_str), fold.cancellation_address(&key.0, &key.1, id, &key.2));
        }
    }
    let map = fold.cancellation_addresses(&key.0, &key.1, &key.2);
    assert_eq!(map.len(), 1);
    assert_eq!(map["1"], "11");
    assert!(check(&fold).current());
}

/// A cash ledger opened by a sourced statement at `opening_ns`, after custody began at
/// `T0 + 2 s`, with its positions' inventory stated: its pool holds unless a claim withholds it.
fn opened_with_claim(measured: bool, claim_cut: u64, effective_ns: Option<u64>) -> Folded {
    let mut view = view::Folded::default();
    if measured {
        measured_clock(&mut view, 1, T0);
    }
    custody(&mut view, 2, T0 + 2 * SECOND);
    position_fact(&mut view, 3, PositionFact::Inventory { attestations: vec![] });
    view.apply(4, at(T0 + 4 * SECOND), &coverage_source().into_event());
    fact_at(&mut view, 4, AccountFact::AttestationSource { source: coverage_source().version().clone() });
    stated(&mut view, 4, T0 + 4 * SECOND, "131.0366");
    // A position resolution states no cash: it is applied only once the fills behind it are
    // read. None are here, so the claim stays unapplied.
    view.apply(
        claim_cut,
        at(T0 + claim_cut * SECOND),
        &Event::AccountEvidence {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            fact: AccountFact::SettlementClaim(Box::new(view::SettlementClaimInput {
                occurrence_id: 501,
                record_id: "resolution".to_owned(),
                posting_id: "res:resolved".to_owned(),
                listing: Agreement::of(Scoped::of(b"control market", b"resolved")),
                before_quantity: Q::from_u64(3),
                after_quantity: Q::zero(),
                yes_payout: Q::one(),
                no_payout: Q::zero(),
                resolution_side: "POSITION_RESOLUTION_SIDE_LONG".to_owned(),
                effective_at: effective_ns.map(view::terms::utc_from_wall_ns),
                stated_cash_amount: None,
            })),
        },
    );
    let ledger = view.account("control", "account", &usd()).expect("cash ledger");
    assert!(ledger.settlement_claims["res:resolved"].applied_cash.is_none());
    view
}

fn withheld_by_claim(view: &View) -> bool {
    matches!(view.pool_cause("control", "account", &usd()), Some(view::PoolCause::SettlementUnapplied))
}

/// A venue's history is read after its balances, so a settlement from before custody began
/// arrives after the opening. The opening already reflects it: it is no condition of the
/// account, and the balance is fundable from the opening on, without waiting for the fills that
/// would rebuild its cash (ACCEPTANCE B2). A settlement the opening does not reflect (booked
/// after its receipt), or that nothing places (booked between custody's start and the opening's
/// receipt, stated with no instant, or read with no measured clock), still withholds the pool
/// until its cash is applied.
#[test]
fn a_settlement_the_opening_reflects_never_withholds_the_pool_however_late_it_arrives() {
    let history = opened_with_claim(true, 9, Some(T0 - 3600 * SECOND));
    assert_eq!(opening(&history), Some(4));
    assert!(history.pool_cause("control", "account", &usd()).is_none());
    assert!(matches!(history.check_account_conservation("control", "account"), Verdict::Established { .. }));
    assert!(matches!(history.check_funded("control", "account", &usd(), &q("131.0366")),
        Funded::Admits { left } if left.is_zero()));
    // Received at or before the opening: within it whatever it states, as before.
    assert!(opened_with_claim(true, 4, Some(T0 + 60 * SECOND)).pool_cause("control", "account", &usd()).is_none());

    let after = opened_with_claim(true, 9, Some(T0 + 6 * SECOND));
    assert_eq!(opening(&after), Some(4));
    assert!(withheld_by_claim(&after));
    assert!(matches!(
        after.check_account_conservation("control", "account"),
        Verdict::Rejected { reason: RejectReason::PostingTermMissing }
    ));
    assert!(withheld_by_claim(&opened_with_claim(true, 9, Some(T0 + 2 * SECOND + SECOND / 2))));
    assert!(withheld_by_claim(&opened_with_claim(true, 9, None)));
    assert!(withheld_by_claim(&opened_with_claim(false, 9, Some(T0 - 3600 * SECOND))));
}
