//! Integration controls for the exact admission boundary. These are explicitly constructed
//! evidence states; real exchange arithmetic is exercised by exact/tests/conservation.rs.

use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict, WitnessKind};
use exact::conservation::{CoverageRequirement, HistoryCoverage, Occurrence, PostingTerm};
use exact::decimal::{read, Exponents};
use exact::funding::{Funded, FundingInvalid};
use exact::name::{Agreement, Asset, Scoped, Source};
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
fn account_with_source(retain_body: bool) -> View {
    let mut view = View::new();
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
fn split_funds_require_history_covering_each_reported_coordinate() {
    use view::state::keeper::{Delivery,Record,Report,Summary,Window};
    let mut view=admitted_account();
    let funds=RetainedSourceDocument::from_bytes(Source::of(Scoped::of(b"control",b"available")),b"AvailableFunds=7".to_vec());
    let version=funds.version().clone();
    balance_at(&mut view,4,q("10"));
    view.apply(5,stamp(),&funds.into_account_event("control","account"));
    fact_at(&mut view,5,AccountFact::AttestationSource{source:version.clone()});
    let available=Event::BalanceAttested{origin:"control".into(),account:"account".into(),asset:usd(),total_cash:None,available:Some(q("7")),hold:None,net_liquidation:None,as_of:None,includes:None,params:Vec::new()};
    view.apply(5,stamp(),&available);
    let total=coverage_source().version().clone();
    let r=|seq|Record{seq,stamp:stamp(),digest:total.digest.clone()};
    view.advance(6,stamp());
    view.record_keeper_delivery(Delivery{origin:"control".into(),account:"account".into(),report:Report::Summary{asset:view::scoped_key(usd().id()),summary:Box::new(Summary{
        window:Window{run_id:1,began:0,stream:1,roster:r(2),request:r(3),id:Some(9),end:r(6)},
        total:r(4),available:Record{digest:version.digest.clone(),..r(5)},net_liquidation:None,fields:std::collections::BTreeMap::new(),
    })}});
    let completion=|completion_id,sources|AccountFact::InceptionCoverage{sources,completion_id,attestation_cut:4,required:vec![CoverageRequirement{stream:1,through:4}],observed:vec![HistoryCoverage{stream:1,from_inception:true,through:4}]};
    fact_at(&mut view,7,completion(2,vec![total.clone()]));
    assert!(matches!(view.check_account_conservation("control","account"),Verdict::Established{..}));
    // The available stated with the bound total (10, at 4) is covered with it; the keeper's
    // later available (7, at 5) is no history's, but it is the keeper's own statement and the
    // lower, so it bounds what funds: 7 less a debit of 1 leaves 6.
    assert!(matches!(view.check_funded("control","account",&usd(),&Q::one()),Funded::Admits{left} if left==q("6")));
    fact_at(&mut view,8,completion(3,vec![total,version]));
    assert!(matches!(view.check_funded("control","account",&usd(),&Q::one()),Funded::Admits{left} if left==q("6")));
    view.apply(9,stamp(),&available);
    assert!(matches!(view.check_funded("control","account",&usd(),&Q::one()),Funded::Admits{left} if left==q("6")));
    // A later available above the bound one does not raise what funds.
    let higher=Event::BalanceAttested{origin:"control".into(),account:"account".into(),asset:usd(),total_cash:None,available:Some(q("12")),hold:None,net_liquidation:None,as_of:None,includes:None,params:Vec::new()};
    view.apply(10,stamp(),&higher);
    assert!(matches!(view.check_funded("control","account",&usd(),&Q::one()),Funded::Admits{left} if left==q("9")));
}

#[test]
fn source_bytes_and_the_same_attestation_cut_are_required_without_erasing_old_versions() {
    assert!(matches!(
        account_with_source(false).check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
        }
    ));
    let mut view = admitted_account();
    let updated = RetainedSourceDocument::from_bytes(
        source().version().source.clone(),
        b"A subsequently amended payment term, effective only for new instructions.".to_vec(),
    );
    view.apply(2, stamp(), &updated.into_event());
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Established { .. }
        ),
        "the old recorded occurrence remains governed by its retained historical version"
    );
    view.apply(
        3,
        stamp(),
        &Event::BalanceAttested {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            total_cash: Some(q("10")),
            available: Some(q("10")),
            hold: Some(Q::zero()),
            net_liquidation: None,
            as_of: None,
            includes: None,
            params: Vec::new(),
        },
    );
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Established { .. }
        ),
        "an unchanged later balance neither renews the coverage nor voids it: the anchored \
         balance stands, and the later one is explained by the postings since (none)"
    );
    assert_eq!(
        view.account("control", "account", &usd())
            .expect("cash account")
            .cash_anchor(None),
        Some(1),
        "the later balance is not the one the history binds"
    );
    fact_at(
        &mut view,
        3,
        AccountFact::AttestationSource {
            source: coverage_source().version().clone(),
        },
    );
    fact_at(
        &mut view,
        4,
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 2,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 11,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 11,
            }],
            attestation_cut: 3,
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
}

#[test]
fn distinct_keeper_ids_cannot_post_one_term_on_one_occurrence_twice() {
    let mut view = admitted_account();
    posting(&mut view, "duplicate-payment", 1, q("10"), None);
    balance(&mut view, q("20"));
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePosting
        }
    ));
}

#[test]
fn positive_admission_needs_every_evidence_coordinate_and_detects_both_residual_signs() {
    let view = admitted_account();
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    assert!(
        matches!(view.check_funded("control", "account", &usd(), &q("2.61")),
        Funded::Admits { left } if left == q("7.39"))
    );
    for wrong in [q("9.9999"), q("10.0001")] {
        let mut changed = view.clone();
        balance(&mut changed, wrong);
        assert!(
            matches!(changed.check_account_conservation("control", "account"),
            Verdict::Refuted { kind: WitnessKind::CashResidual, violation, .. } if violation == q("0.0001"))
        );
        assert!(matches!(
            changed.check_funded("control", "account", &usd(), &Q::zero()),
            Funded::Invalid {
                reason: FundingInvalid::ConservationRefused
            }
        ));
    }
    let mut missing = view.clone();
    fact(
        &mut missing,
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 2,
            required: vec![],
            observed: vec![],
            attestation_cut: 1,
        },
    );
    assert!(matches!(
        missing.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    let mut wrong_cause = view;
    // Even if a new cash posting and its balance offset agree, an absent cause cannot be invented.
    wrong_cause.apply(
        2,
        stamp(),
        &Event::CashPosting {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: usd(),
            posting_id: "unbound".to_owned(),
            amount: q("1"),
            kind: "payment".to_owned(),
            effective_at: None,
            order: None,
        },
    );
    balance_at(&mut wrong_cause, 3, q("11"));
    fact_at(
        &mut wrong_cause,
        4,
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 2,
            attestation_cut: 3,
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
        wrong_cause.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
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
fn native_position_inventory_pins_each_attestation_and_has_separate_coverage() {
    let mut view = admitted_account();
    let listing = Agreement::of(Scoped::of(b"control instrument", b"native-quantity"));
    // A new native position fact invalidates the old complete inventory, even if its number is zero.
    position_fact(
        &mut view,
        2,
        PositionFact::Attestation {
            listing: listing.clone(),
            quantity: Q::zero(),
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    position_fact(
        &mut view,
        2,
        PositionFact::Inventory {
            attestations: vec![(listing.clone(), 2)],
        },
    );
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ),
        "inventory needs its own coverage"
    );
    position_fact(
        &mut view,
        2,
        PositionFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            required: vec![CoverageRequirement {
                stream: 2,
                through: 12,
            }],
            observed: vec![HistoryCoverage {
                stream: 2,
                from_inception: true,
                through: 12,
            }],
            inventory_cut: 2,
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    position_fact(
        &mut view,
        3,
        PositionFact::Attestation {
            listing: listing.clone(),
            quantity: Q::zero(),
        },
    );
    position_fact(
        &mut view,
        3,
        PositionFact::Inventory {
            attestations: vec![(listing.clone(), 2)],
        },
    );
    position_fact(
        &mut view,
        3,
        PositionFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            required: vec![CoverageRequirement {
                stream: 2,
                through: 13,
            }],
            observed: vec![HistoryCoverage {
                stream: 2,
                from_inception: true,
                through: 13,
            }],
            inventory_cut: 3,
        },
    );
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ),
        "old constituent cut is not the latest reading"
    );
    position_fact(
        &mut view,
        3,
        PositionFact::Inventory {
            attestations: vec![(listing, 3)],
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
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
fn cash_coverage_follows_backfill_and_is_invalidated_by_new_offsetting_postings() {
    let mut view = admitted_account();
    // Keeper balance was received at cut 1. Older history may arrive afterward while its
    // inception traversal is still in progress; its completed assertion is received at cut 4.
    posting_at(&mut view, 2, "historical-credit", 2, q("0.01"), None);
    posting_at(&mut view, 3, "historical-debit", 3, q("-0.01"), None);
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    let completion = AccountFact::InceptionCoverage {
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
    };
    fact_at(&mut view, 4, completion.clone());
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Established { .. }
        ),
        "backfill before completion is admitted against its earlier keeper attestation"
    );
    // Receipt of the same keeper fact is not new history and cannot invalidate complete evidence.
    posting_at(&mut view, 5, "historical-credit", 2, q("0.01"), None);
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Admits { .. }
    ));

    // These distinct new postings sum to zero, but were absent when the traversal completed.
    posting_at(&mut view, 6, "new-credit", 4, q("0.01"), None);
    posting_at(&mut view, 7, "new-debit", 5, q("-0.01"), None);
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Invalid {
            reason: FundingInvalid::ConservationRefused
        }
    ));
    fact_at(&mut view, 8, completion.clone());
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ),
        "redelivery of the old completion cannot cover later postings"
    );
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Invalid {
            reason: FundingInvalid::ConservationRefused
        }
    ));
    let ledger = view
        .account("control", "account", &usd())
        .expect("cash account");
    assert_eq!(ledger.active_inception_completion, Some(2));
    assert_eq!(
        ledger
            .inception_completions
            .get(&2)
            .expect("completion")
            .first_received_cut,
        4
    );

    fact_at(
        &mut view,
        9,
        AccountFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            completion_id: 3,
            attestation_cut: 1,
            required: vec![CoverageRequirement {
                stream: 1,
                through: 30,
            }],
            observed: vec![HistoryCoverage {
                stream: 1,
                from_inception: true,
                through: 30,
            }],
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Admits { .. }
    ));
    fact_at(&mut view, 10, completion);
    let ledger = view
        .account("control", "account", &usd())
        .expect("cash account");
    assert_eq!(
        ledger.active_inception_completion,
        Some(3),
        "old completion replay cannot replace a newer completion"
    );
    assert_eq!(ledger.inception_completions.len(), 3);
    assert_eq!(
        ledger
            .inception_completions
            .get(&2)
            .expect("old completion")
            .first_received_cut,
        4
    );
    assert_eq!(
        ledger
            .inception_completions
            .get(&3)
            .expect("new completion")
            .first_received_cut,
        9
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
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
        view.check_inception_cash(original),
        Verdict::Established { .. }
    ));
}

#[test]
fn keeper_snapshots_share_the_native_conservation_attestation() {
    let mut view = admitted_account();
    let listing = Agreement::of(Scoped::of(b"control", b"native-position"));
    view.apply(
        2,
        stamp(),
        &Event::PositionAttested {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: Some(usd()),
            listing: listing.clone(),
            qty: q("5"),
            cost_basis: Some(q("2.50")),
            realized_pnl: Some(q("0.25")),
            unrealized_pnl: Some(q("-0.50")),
        },
    );
    assert!(
        matches!(
            view.check_account_conservation("control", "account"),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ),
        "a new keeper snapshot cannot live outside the conservation inventory"
    );
    assert!(matches!(
        view.check_funded("control", "account", &usd(), &q("1")),
        Funded::Invalid {
            reason: FundingInvalid::ConservationRefused
        }
    ));
    let snapshots = view.positions();
    assert_eq!(snapshots.len(), 1);
    let recorded = snapshots.values().next().expect("keeper snapshot");
    assert!(recorded.qty == q("5"));
    assert!(recorded.asset == Some(usd()));
    assert!(recorded.cost_basis == Some(q("2.50")));
    assert!(recorded.realized_pnl == Some(q("0.25")));
    assert!(recorded.unrealized_pnl == Some(q("-0.50")));
    assert_eq!(recorded.cut, 2);

    // A native quantity without a currency replaces that same attestation, without inventing
    // a currency or retaining stale valuation metadata from the earlier snapshot.
    position_fact(
        &mut view,
        3,
        PositionFact::Attestation {
            listing: listing.clone(),
            quantity: Q::zero(),
        },
    );
    let snapshots = view.positions();
    assert_eq!(snapshots.len(), 1);
    let recorded = snapshots.values().next().expect("native snapshot");
    assert!(recorded.qty.is_zero());
    assert!(recorded.asset.is_none());
    assert!(recorded.cost_basis.is_none());
    assert!(recorded.realized_pnl.is_none());
    assert!(recorded.unrealized_pnl.is_none());
    assert_eq!(recorded.cut, 3);
    position_fact(
        &mut view,
        4,
        PositionFact::Inventory {
            attestations: vec![(listing.clone(), 3)],
        },
    );
    position_fact(
        &mut view,
        4,
        PositionFact::InceptionCoverage {
            sources: vec![coverage_source().version().clone()],
            inventory_cut: 4,
            required: vec![CoverageRequirement {
                stream: 2,
                through: 20,
            }],
            observed: vec![HistoryCoverage {
                stream: 2,
                from_inception: true,
                through: 20,
            }],
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Established { .. }
    ));

    view.apply(
        5,
        stamp(),
        &Event::PositionAttested {
            origin: "control".to_owned(),
            account: "account".to_owned(),
            asset: None,
            listing,
            qty: q("1"),
            cost_basis: None,
            realized_pnl: None,
            unrealized_pnl: None,
        },
    );
    assert!(matches!(
        view.check_account_conservation("control", "account"),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
}
