//! Integration controls for the exact admission boundary. These are explicitly constructed
//! evidence states; real exchange arithmetic is exercised by exact/tests/conservation.rs.

use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict};
use exact::conservation::{CoverageRequirement, HistoryCoverage, Occurrence, PostingTerm};
use exact::decimal::{read, Exponents};
use exact::funding::{Funded, FundingInvalid};
use exact::name::{Agreement, Asset, Party, Scoped, Source};
use exact::num::Q;
use view::{AccountFact, Event, PositionFact, RetainedSourceDocument, Stamp, View};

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
fn fact(view: &mut View, value: AccountFact) {
    fact_at(view, 1, value);
}
fn fact_at(view: &mut View, cut: u64, value: AccountFact) {
    if matches!(
        &value,
        AccountFact::InceptionCoverage { .. } | AccountFact::Occurrence { .. }
    ) {
        view.apply(cut, stamp(), &coverage_source().into_event());
    }
    if let AccountFact::Occurrence { occurrence } = &value {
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
fn position_fact(view: &mut View, cut: u64, value: PositionFact) {
    if matches!(
        &value,
        PositionFact::InceptionCoverage { .. } | PositionFact::Occurrence { .. }
    ) {
        view.apply(cut, stamp(), &coverage_source().into_event());
    }
    if let PositionFact::Occurrence { occurrence } = &value {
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
fn balance(view: &mut View, amount: Q) {
    balance_at(view, 1, amount);
}
fn balance_at(view: &mut View, cut: u64, amount: Q) {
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
fn posting(view: &mut View, id: &str, occurrence_id: u64, amount: Q, order: Option<&str>) {
    posting_at(view, 1, id, occurrence_id, amount, order);
}
fn posting_at(
    view: &mut View,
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
fn posting_booked(view: &mut View, cut: u64, id: &str, occurrence_id: u64, amount: Q, booked_ns: u64) {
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
fn account_with_source(retain_body: bool) -> View {
    let mut view = View::new();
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
    fact(
        &mut view,
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 1,
            attestation_cut: 1,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 10,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 10,
            }],
        },
    );
    position_fact(
        &mut view,
        1,
        PositionFact::Inventory {
            attestations: vec![],
        },
    );
    position_fact(
        &mut view,
        1,
        PositionFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            inventory_cut: 1,
            required: vec![CoverageRequirement {
                stream: 2,
                through: 10,
            }],
            observed: vec![HistoryCoverage {
                stream: 2,
                from_inception: true,
                through: 10,
            }],
        },
    );
    posting(&mut view, "deposit", 1, q("10"), None);
    balance(&mut view, q("10"));
    view
}
fn admitted_account() -> View {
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
fn closure_is_retained_until_reconciliation_and_never_omits_a_linked_posting() {
    let mut view = admitted_account();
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
    assert!(
        matches!(view.check_funded("control", "account", &usd(), &q("7.39")),
        Funded::Admits { left } if left.is_zero())
    );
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

#[test]
fn completion_identity_conflicts_preserve_the_original_evidence_and_refuse_funding() {
    let original = admitted_account();
    let recorded = original
        .account("control", "account", &usd())
        .expect("cash account")
        .inception_completions
        .get(&1)
        .expect("original completion")
        .clone();
    let conflicts = [
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 1,
            attestation_cut: 1,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 11,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 10,
            }],
        },
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 1,
            attestation_cut: 1,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 10,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 11,
            }],
        },
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 1,
            attestation_cut: 2,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 10,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 10,
            }],
        },
    ];
    for conflicting in conflicts {
        let mut view = original.clone();
        fact_at(
            &mut view,
            2,
            AccountFact::InceptionCoverage {
                sources: vec![coverage_source().version().clone()],
                completion_id: 2,
                attestation_cut: 1,
                required: vec![CoverageRequirement {
                    stream: 1,
                    through: 20,
                }],
                observed: vec![HistoryCoverage {
                    stream: 1,
                    from_inception: true,
                    through: 20,
                }],
            },
        );
        assert!(matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Established { .. }
        ));
        fact_at(&mut view, 3, conflicting);
        let ledger = view
            .account("control", "account", &usd())
            .expect("cash account");
        assert_eq!(ledger.active_inception_completion, Some(2));
        assert_eq!(ledger.inception_completions.len(), 2);
        assert!(
            ledger
                .inception_completions
                .get(&1)
                .expect("original completion")
                == &recorded
        );
        assert_eq!(ledger.conflicts.len(), 1);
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
}

#[test]
fn completion_identities_are_scoped_to_origin_account_and_asset() {
    let mut view = admitted_account();
    let scopes = [
        ("other-origin", "account", usd()),
        ("control", "other-account", usd()),
        (
            "control",
            "account",
            Asset::of(Scoped::of(b"asset", b"EUR")),
        ),
    ];
    for (origin, account, asset) in scopes {
        view.apply(
            2,
            stamp(),
            &Event::AccountEvidence {
                origin: origin.to_owned(),
                account: account.to_owned(),
                asset: asset.clone(),
                fact: AccountFact::InceptionCoverage {
                    sources: vec![coverage_source().version().clone()],
                    completion_id: 1,
                    attestation_cut: 2,
                    required: vec![CoverageRequirement {
                        stream: 1,
                        through: 20,
                    }],
                    observed: vec![HistoryCoverage {
                        stream: 1,
                        from_inception: true,
                        through: 20,
                    }],
                },
            },
        );
        let ledger = view
            .account(origin, account, &asset)
            .expect("distinct cash scope");
        assert!(ledger.conflicts.is_empty());
        assert_eq!(ledger.active_inception_completion, Some(1));
        let completion = ledger
            .inception_completions
            .get(&1)
            .expect("scoped completion");
        assert_eq!(completion.attestation_cut, 2);
        assert_eq!(completion.first_received_cut, 2);
    }
    let original = view
        .account("control", "account", &usd())
        .expect("original cash account");
    assert!(original.conflicts.is_empty());
    let completion = original
        .inception_completions
        .get(&1)
        .expect("original completion");
    assert_eq!(completion.attestation_cut, 1);
    assert_eq!(completion.first_received_cut, 1);
    assert!(matches!(
        view.check_opening_cash(original),
        Verdict::Established { .. }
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
fn custody(view: &mut View, cut: u64, wall_ns: u64) {
    view.apply(
        cut,
        at(wall_ns),
        &Event::WordStated {
            acting: vec!["control".to_owned()],
        },
    );
}
/// A time authority measured this desk's clock at offset zero within one millisecond.
fn measured_clock(view: &mut View, cut: u64, wall_ns: u64) {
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
fn stated(view: &mut View, cut: u64, wall_ns: u64, total: &str) {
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
fn booked(view: &mut View, cut: u64, wall_ns: u64, id: &str, amount: &str, booked_ns: Option<u64>) {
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
    let mut view = View::new();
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
    let mut view = View::new();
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
    let mut unmeasured = View::new();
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
    view.retire_all_session_books();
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
    let inventory = |view: &mut View, cut: u64, quantity: &str| {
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
    let mut view = View::new();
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
