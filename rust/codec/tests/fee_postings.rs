use std::path::Path;

use exact::certificate::Verdict;
use view::{Stamp, View};

fn source_view() -> View {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&dir).expect("original governing sources");
    let mut view = View::new();
    for event in bundle
        .declarations
        .iter()
        .chain(codec::accounting::archived_documents(&dir, &bundle.declarations).iter())
    {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            event,
        );
    }
    view.prepare_source_texts()
        .expect("original governing PDF text");
    view
}

fn apply(view: &mut View, cut: u64, payload: &[u8]) {
    for event in codec::decode_frame(
        "polymarket-us",
        "rest/activities",
        "fee-source-control",
        1,
        payload,
    )
    .expect("native activities")
    {
        view.apply(
            cut,
            Stamp {
                wall_ns: 1_796_500_000_000_000_000 + cut,
                monotonic_ns: cut,
            },
            &event,
        );
    }
}

#[test]
fn native_fee_is_derived_from_the_published_law_not_the_collected_commission() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native fixture");
    let native = fixture["payload"].clone();
    let mut view = source_view();
    apply(
        &mut view,
        1,
        &serde_json::to_vec(&native).expect("native JSON"),
    );
    let ledger = view
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("account");
    assert_eq!(ledger.fee_posting_inputs.len(), 1);
    let id = ledger
        .fee_posting_inputs
        .keys()
        .next()
        .expect("native fee ID");
    match view.check_recorded_fee(ledger, id) {
        Ok(Verdict::Established { .. }) => {}
        Ok(Verdict::Rejected { .. } | Verdict::Refuted { .. }) => {
            panic!("native fee equality failed")
        }
        Err(reason) => panic!("native fee evidence failed: {reason}"),
    }
    let amount = &ledger.postings[id].amount;
    assert!(matches!(
        view.check_recorded_posting(ledger, id, amount),
        Verdict::Established { .. }
    ));
    assert!(
        matches!(
            view.check_recorded_posting(ledger, id, &amount.sub(&exact::num::Q::one())),
            Verdict::Refuted { .. }
        ),
        "the posting query must check the supplied amount, not re-read the original receipt"
    );

    let mut changed = native;
    let trade = changed["activities"]
        .as_array_mut()
        .expect("activities")
        .iter_mut()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("native trade");
    trade["trade"]["aggressorExecution"]["commissionNotionalCollected"]["value"] =
        serde_json::json!("0.04");
    let mut adverse = source_view();
    apply(
        &mut adverse,
        1,
        &serde_json::to_vec(&changed).expect("adverse JSON"),
    );
    let ledger = adverse
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("account");
    assert!(
        matches!(
            adverse.check_recorded_fee(ledger, id),
            Ok(Verdict::Refuted { .. })
        ),
        "changing only the recorded charge must fail its independent law"
    );
}

#[test]
fn execution_assessment_preserves_original_identity_and_checks_the_requested_amount() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native fixture");
    let mut view = source_view();
    apply(
        &mut view,
        1,
        &serde_json::to_vec(&fixture["payload"]).expect("original JSON"),
    );
    let ledger = view
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("native account");
    let (id, statements) = ledger
        .execution_fee_assessments
        .iter()
        .next()
        .expect("original execution assessment");
    let statement = &statements[0].0;
    let amount = &ledger.postings[id].amount;
    let assessed = view
        .check_recorded_fee_assessment(ledger, id, amount)
        .expect("retained issuer execution authority");
    assert!(
        matches!(assessed.basis, view::FeeAssessmentBasis::IssuerStatement { occurrence_id }
        if occurrence_id == statement.occurrence_id)
    );
    assert!(matches!(
        assessed.scope,
        view::FeeAssessmentScope::Execution
    ));
    assert_eq!(assessed.posting_ids, vec![id.clone()]);
    assert!(matches!(assessed.verdict, Verdict::Established { .. }));
    assert!(matches!(
        view.check_recorded_posting(ledger, id, &amount.sub(&exact::num::Q::one())),
        Verdict::Refuted { .. }
    ));

    let mut no_schedule_inputs = ledger.clone();
    no_schedule_inputs.fee_posting_inputs.remove(id);
    assert!(
        matches!(
            view.check_recorded_posting(&no_schedule_inputs, id, amount),
            Verdict::Established { .. }
        ),
        "a recorded execution assessment does not require a prospective fee schedule or order prefix"
    );

    let mut foreign_order = ledger.clone();
    foreign_order
        .execution_fee_assessments
        .get_mut(id)
        .expect("assessment")[0]
        .0
        .order_id = "unrelated-order".to_owned();
    assert!(matches!(
        view.check_recorded_fee_assessment(&foreign_order, id, amount),
        Err("invalid native execution fee assessment identity")
    ));

    let mut duplicated = ledger.clone();
    let duplicate_id = "duplicate-original-assessment".to_owned();
    let mut duplicate = statement.clone();
    duplicate.posting_id = duplicate_id.clone();
    duplicated.execution_fee_assessments.insert(
        duplicate_id.clone(),
        vec![(duplicate, duplicated.evidence_cut)],
    );
    let mut duplicate_posting = ledger.postings[id].clone();
    duplicate_posting.posting_id = duplicate_id.clone();
    duplicated.postings.insert(duplicate_id, duplicate_posting);
    assert!(
        matches!(
            view.check_recorded_fee_assessment(&duplicated, id, amount),
            Err("duplicate native execution fee assessment member")
        ),
        "one native assessed commission cannot justify two keeper postings"
    );

    let mut foreign_posting = ledger.clone();
    foreign_posting
        .execution_fee_assessments
        .get_mut(id)
        .expect("assessment")[0]
        .0
        .posting_id = "unrelated-posting".to_owned();
    assert!(matches!(
        view.check_recorded_fee_assessment(&foreign_posting, id, amount),
        Err("invalid native execution fee assessment identity")
    ));

    let mut changed_clock = ledger.clone();
    changed_clock
        .execution_fee_assessments
        .get_mut(id)
        .expect("assessment")[0]
        .0
        .executed_at =
        codec::num::parse_rfc3339("polymarket-us", "2026-01-01T00:00:00Z").expect("control clock");
    assert!(matches!(
        view.check_recorded_fee_assessment(&changed_clock, id, amount),
        Err("invalid native execution fee assessment identity")
    ));

    let mut changed_occurrence = ledger.clone();
    changed_occurrence
        .execution_fee_assessments
        .get_mut(id)
        .expect("assessment")[0]
        .0
        .occurrence_id ^= 1;
    assert!(matches!(
        view.check_recorded_fee_assessment(&changed_occurrence, id, amount),
        Err("execution fee assessment disagrees with native fee inputs")
    ));

    let mut missing_source = no_schedule_inputs.clone();
    missing_source
        .occurrence_sources
        .remove(&statement.occurrence_id);
    assert!(matches!(
        view.check_recorded_fee_assessment(&missing_source, id, amount),
        Err("missing retained native execution fee assessment")
    ));

    let mut conflicting = ledger.clone();
    let mut changed = statement.clone();
    changed.assessed_fee = changed.assessed_fee.add(&exact::num::Q::one());
    conflicting.evidence_cut += 1;
    conflicting
        .execution_fee_assessments
        .get_mut(id)
        .expect("assessment history")
        .push((changed, conflicting.evidence_cut));
    assert!(
        matches!(
            view.check_recorded_fee_assessment(&conflicting, id, amount),
            Err("conflicting native execution fee assessment")
        ),
        "a later conflicting observation is not an authorized trade correction"
    );

    let retained = ledger.clone();
    let id = id.clone();
    let amount = amount.clone();
    let mut exception = view
        .venue_terms()
        .values()
        .find(|term| term.id == "pmus.execution_fee_assessment")
        .expect("issuer authority")
        .clone();
    exception.id = "unresolved-execution-assessment-exception".to_owned();
    exception.scope.when.push(view::TermCondition {
        term: "assessment_class".to_owned(),
        values: vec!["special-class".to_owned()],
    });
    view.apply(
        2,
        Stamp {
            wall_ns: 2,
            monotonic_ns: 2,
        },
        &view::Event::VenueTermDeclared(exception),
    );
    assert!(matches!(
        view.check_recorded_fee_assessment(&retained, &id, &amount),
        Err("missing retained issuer execution fee authority")
    ));
}

#[test]
fn issuer_reported_rebate_and_published_schedule_discrepancy_remain_distinct() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native fixture");
    let mut native = fixture["payload"].clone();
    let trade = native["activities"]
        .as_array_mut()
        .expect("activities")
        .iter_mut()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("native trade");
    trade["trade"]["aggressorExecution"]["commissionNotionalCollected"]["value"] =
        serde_json::json!("-0.03");
    let mut view = source_view();
    apply(
        &mut view,
        1,
        &serde_json::to_vec(&native).expect("signed rebate control"),
    );
    let ledger = view
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("native account");
    let id = ledger
        .execution_fee_assessments
        .keys()
        .next()
        .expect("assessment");
    let amount = &ledger.postings[id].amount;
    assert!(amount.is_positive());
    assert!(matches!(
        view.check_recorded_fee(ledger, id),
        Ok(Verdict::Refuted { .. })
    ));
    let assessment = view
        .check_recorded_fee_assessment(ledger, id, amount)
        .expect("signed native assessment");
    assert!(matches!(
        assessment.basis,
        view::FeeAssessmentBasis::IssuerStatement { .. }
    ));
    assert!(matches!(assessment.verdict, Verdict::Established { .. }));
    assert!(matches!(
        view.check_recorded_posting(ledger, id, &amount.add(&exact::num::Q::one())),
        Verdict::Refuted { .. }
    ));
}

#[test]
fn historical_fee_does_not_require_order_entry_lot_or_tick_metadata() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native fixture");
    let mut native = fixture["payload"].clone();
    for activity in native["activities"]
        .as_array_mut()
        .expect("native activities")
    {
        if activity["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let market = activity["trade"]["market"]
            .as_object_mut()
            .expect("native market");
        market.remove("orderPriceMinTickSize");
        market.remove("minimumTradeQty");
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&dir).expect("original governing sources");
    let mut view = View::new();
    for event in bundle
        .declarations
        .iter()
        .filter(|event| {
            !matches!(event,
        view::Event::VenueTermDeclared(term) if matches!(term.rule,
            view::VenueTermRule::LeastFill { .. } | view::VenueTermRule::PriceTick { .. }))
        })
        .chain(codec::accounting::archived_documents(&dir, &bundle.declarations).iter())
    {
        view.apply(
            0,
            Stamp {
                wall_ns: 0,
                monotonic_ns: 0,
            },
            event,
        );
    }
    apply(
        &mut view,
        1,
        &serde_json::to_vec(&native).expect("native JSON"),
    );
    let ledger = view
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("account");
    let (id, input) = ledger.fee_posting_inputs.iter().next().expect("native fee");
    let fee = view
        .resolve_fee_terms(ledger, input)
        .expect("fee-relevant facts remain present");
    assert!(!fee.term_ids_used.is_empty());
    assert!(matches!(
        view.check_recorded_fee(ledger, id),
        Ok(Verdict::Established { .. })
    ));
    let code = std::str::from_utf8(input.listing.id().code()).expect("native listing code");
    assert!(
        view.resolve_venue_terms(
            &ledger.origin,
            &ledger.account,
            code,
            None,
            &input.context,
            &input.terms_at
        )
        .is_err(),
        "order admission still needs its lot and tick terms"
    );
}

#[test]
fn an_unresolved_exception_cannot_select_a_broad_fee_default() {
    let view = source_view();
    let original = view
        .venue_terms()
        .values()
        .find(|term| term.id == "pmus.taker_fee_api_straight")
        .expect("actual governing fee declaration");
    let mut exception = original.clone();
    exception.id = "adverse-scope-exception".to_owned();
    exception.scope.when.push(view::TermCondition {
        term: "assessment_class".to_owned(),
        values: vec!["different-class".to_owned()],
    });
    // The additional condition is an adversarial change to the original source program.
    // Absence of its native field supplies no evidence that the exception does not apply.
    let mut context = std::collections::BTreeMap::from([
        ("order_entry".to_owned(), "api".to_owned()),
        ("product_kind".to_owned(), "straight".to_owned()),
    ]);
    let at = view::terms::utc_from_wall_ns(1_796_500_000_000_000_000);
    let select = |context: &std::collections::BTreeMap<String, String>| {
        view::terms::select_venue_term(
            [original, &exception].into_iter(),
            "polymarket-us",
            Some(view::TermRole::Taker),
            context,
            &at,
            |rule| {
                if let view::VenueTermRule::FeeFormula(value) = rule {
                    Some(value)
                } else {
                    None
                }
            },
        )
    };
    assert!(matches!(
        select(&context),
        Err("missing_venue_term_context")
    ));
    context.insert("assessment_class".to_owned(), "original-class".to_owned());
    let (selected, _) = select(&context)
        .expect("known mismatch excludes exception")
        .expect("original rule");
    assert_eq!(selected.id, original.id);
    context.insert("assessment_class".to_owned(), "different-class".to_owned());
    let (selected, _) = select(&context)
        .expect("known matching scope")
        .expect("specific rule");
    assert_eq!(selected.id, exception.id);
}

#[test]
fn native_series_fee_snapshot_is_bound_to_its_original_observed_cut_and_time() {
    use exact::name::{Agreement, Scoped};
    use view::terms::TermParameterQuery;
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/catalog/rest_series_list.json"
    ))
    .expect("retained native series catalog");
    let native = &fixture["payload"];
    let first = &native["series"][0];
    let agreement = Agreement::of(Scoped::of(
        b"kalshi series",
        first["ticker"].as_str().expect("native ticker").as_bytes(),
    ));
    let metadata_at = codec::num::parse_rfc3339(
        "kalshi",
        first["last_updated_ts"]
            .as_str()
            .expect("native metadata clock"),
    )
    .expect("valid metadata clock");
    let at = codec::num::parse_rfc3339(
        "kalshi",
        fixture["captured_utc"]
            .as_str()
            .expect("original receipt clock"),
    )
    .expect("valid original receipt clock");
    let wall_ns = 1_796_663_400_341_863_000;
    assert!(view::terms::utc_from_wall_ns(wall_ns).ticks_ns() == at.ticks_ns());
    let payload = serde_json::to_vec(native).expect("original native payload");
    let original_source = codec::accounting::native_document("kalshi", "rest/series", "", &payload)
        .version()
        .clone();
    let mut view = View::new();
    for event in codec::decode_frame("kalshi", "rest/series", "", 1, &payload)
        .expect("native catalog decode")
    {
        view.apply(
            1,
            Stamp {
                wall_ns,
                monotonic_ns: 1,
            },
            &event,
        );
    }
    let original = view
        .agreement_terms_observed_at(&agreement, 1)
        .expect("original snapshot observation");
    assert!(original.sources.contains(&original_source));
    assert!(view.has_retained_source(&original_source));
    let context = view::terms::build_parameter_context("", original.params, &[]);
    assert_eq!(
        context.get("fee_type").map(String::as_str),
        first["fee_type"].as_str()
    );
    let query = TermParameterQuery::Observed { at: &at, cut: 1 };
    let (applicable, sources) = view
        .venue_term_context_query("kalshi", None, &agreement, query, &[])
        .expect("exact original observed source context");
    assert_eq!(applicable.get("fee_type"), context.get("fee_type"));
    assert!(sources.contains(&original_source));
    for (at, cut) in [
        (at.clone(), 2),
        (view::terms::utc_from_wall_ns(wall_ns - 1), 1),
        (view::terms::utc_from_wall_ns(wall_ns + 1), 1),
    ] {
        let (uncovered, _) = view
            .venue_term_context_query(
                "kalshi",
                None,
                &agreement,
                TermParameterQuery::Observed { at: &at, cut },
                &[],
            )
            .expect("uncovered context");
        assert!(
            !uncovered.contains_key("fee_type"),
            "no observation from another cut or time"
        );
    }
    for at in [
        &metadata_at,
        &at,
        &view::terms::utc_from_wall_ns(wall_ns + 1),
    ] {
        assert!(view.agreement_terms_revision_at(&agreement, at).is_none());
        assert!(
            view.agreement_terms_at(&agreement, at).is_none(),
            "metadata does not establish a fee-effective interval"
        );
    }
    assert!(matches!(
        view.venue_term_context_query(
            "kalshi",
            None,
            &agreement,
            query,
            &[("fee_type".to_owned(), "unrelated-fee-program".to_owned())]
        ),
        Err("conflicting_native_term_context")
    ));
}

#[test]
fn original_current_account_rate_is_usable_only_at_its_observed_cut_and_time() {
    use exact::decimal::{Exponents, read};
    use exact::num::{Int, Mag, Sign};
    use view::terms::TermParameterQuery;

    let product: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .expect("original public product");
    let fees: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json"
    ))
    .expect("original fee-tier observation");
    let mut view = source_view();
    let account = "observed-rate-control";
    let mut fee_stamp = None;
    for (cut, channel, document) in [
        (1, "rest/product", &product),
        (2, "rest/transaction_summary", &fees),
    ] {
        let at = codec::num::parse_rfc3339(
            "coinbase",
            document["captured_utc"]
                .as_str()
                .expect("original capture clock"),
        )
        .expect("original UTC");
        let wall_ns = match at.ticks_ns() {
            Int::Of {
                sign: Sign::Pos,
                mag,
            } => match mag.as_mag() {
                Mag::Small { value } => *value,
                Mag::Wide { .. } => panic!("original capture clock exceeds the tape timestamp"),
            },
            Int::Zero
            | Int::Of {
                sign: Sign::Neg, ..
            } => panic!("original positive capture clock"),
        };
        for event in codec::decode_frame(
            "coinbase",
            channel,
            account,
            1,
            &serde_json::to_vec(&document["payload"]).expect("original response body"),
        )
        .expect("native response decoding")
        {
            view.apply(
                cut,
                Stamp {
                    wall_ns,
                    monotonic_ns: cut,
                },
                &event,
            );
        }
        if cut == 2 {
            fee_stamp = Some((at, wall_ns));
        }
    }
    let (at, wall_ns) = fee_stamp.expect("original fee observation clock");
    let listing = product["payload"]["product_id"]
        .as_str()
        .expect("native product identity");
    let tags = [("order_entry".to_owned(), "api".to_owned())];
    let resolved = view
        .resolve_venue_terms_query(
            "coinbase",
            account,
            listing,
            None,
            &tags,
            TermParameterQuery::Observed { at: &at, cut: 2 },
        )
        .expect("the actual observed fee tier funds the same observed point");
    let expected = read(
        fees["payload"]["fee_tier"]["taker_fee_rate"]
            .as_str()
            .expect("native taker rate")
            .as_bytes(),
        Exponents::None,
    )
    .expect("exact native rate");
    assert!(resolved.taker_rate == expected);
    assert!(!resolved.parameter_sources.is_empty());
    assert!(
        resolved
            .parameter_sources
            .iter()
            .all(|source| view.has_retained_source(source))
    );
    assert!(
        view.resolve_venue_terms("coinbase", account, listing, None, &tags, &at)
            .is_err(),
        "an undated observation is not an issuer-effective revision"
    );
    for (time, cut) in [
        (at.clone(), 3),
        (view::terms::utc_from_wall_ns(wall_ns - 1), 2),
        (view::terms::utc_from_wall_ns(wall_ns + 1), 2),
    ] {
        assert!(
            view.resolve_venue_terms_query(
                "coinbase",
                account,
                listing,
                None,
                &tags,
                TermParameterQuery::Observed { at: &time, cut }
            )
            .is_err(),
            "the original point cannot authorize another cut, earlier time or future time"
        );
    }
}

#[test]
fn an_execution_subset_cannot_manufacture_zero_opening_fee_carry() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native activity");
    let mut view = source_view();
    let events = codec::decode_frame(
        "polymarket-us",
        "rest/activities",
        "fee-source-control",
        1,
        &serde_json::to_vec(&fixture["payload"]).expect("native payload"),
    )
    .expect("native activity decode");
    for mut event in events {
        if matches!(
            event,
            view::Event::AccountEvidence {
                fact: view::AccountFact::OrderStatement { .. },
                ..
            }
        ) {
            continue;
        }
        if let view::Event::AccountEvidence {
            fact: view::AccountFact::FeePostingInputs { posting },
            ..
        } = &mut event
        {
            posting.cumulative_quantity = None;
        }
        view.apply(
            1,
            Stamp {
                wall_ns: 1_796_500_000_000_000_001,
                monotonic_ns: 1,
            },
            &event,
        );
    }
    let ledger = view
        .account(
            "polymarket-us",
            "fee-source-control",
            &codec::num::usd_asset(),
        )
        .expect("native account");
    let id = ledger.fee_posting_inputs.keys().next().expect("native fee");
    assert!(matches!(
        view.check_recorded_fee(ledger, id),
        Err("missing native order execution prefix")
    ));
}

#[test]
fn issuer_fee_statement_establishes_only_its_complete_role_totals() {
    let orders: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_orders.json"
    ))
    .expect("retained native orders");
    let fills: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
    ))
    .expect("retained native executions");
    let mut view = source_view();
    view.prepare_source_texts()
        .expect("original rulebook PDF text");
    for (cut, channel, fixture) in [(1, "rest/orders", &orders), (2, "rest/fills", &fills)] {
        for event in codec::decode_frame(
            "kalshi",
            channel,
            "issuer-fee-control",
            1,
            &serde_json::to_vec(&fixture["payload"]).expect("original native payload"),
        )
        .expect("native accounting response")
        {
            view.apply(
                cut,
                Stamp {
                    wall_ns: cut,
                    monotonic_ns: cut,
                },
                &event,
            );
        }
    }
    let ledger = view
        .account("kalshi", "issuer-fee-control", &codec::num::usd_asset())
        .expect("native account");
    let (id, input) = ledger
        .fee_posting_inputs
        .iter()
        .next()
        .expect("native fee member");
    let amount = &ledger.postings[id].amount;
    let assessment = view
        .check_recorded_fee_assessment(ledger, id, amount)
        .expect("retained completed issuer assessment");
    assert!(matches!(
        assessment.basis,
        view::FeeAssessmentBasis::IssuerStatement { .. }
    ));
    assert!(matches!(
        assessment.scope,
        view::FeeAssessmentScope::OrderTotal
    ));
    assert_eq!(assessment.posting_ids.len(), 2);
    assert!(matches!(assessment.verdict, Verdict::Established { .. }));
    assert!(
        matches!(
            view.check_recorded_posting(ledger, id, amount),
            Verdict::Rejected { .. }
        ),
        "an order-total statement must not authorize one member's allocation"
    );

    let changed = amount.sub(&exact::num::Q::one());
    assert!(
        matches!(
            view.check_recorded_fee_assessment(ledger, id, &changed)
                .expect("same complete group")
                .verdict,
            Verdict::Refuted { .. }
        ),
        "the supplied amount is checked against the independent issuer total"
    );

    let other = assessment
        .posting_ids
        .iter()
        .find(|member| *member != id)
        .expect("second native execution");
    let mut missing = ledger.clone();
    missing.fee_posting_inputs.remove(other);
    assert!(matches!(
        view.check_recorded_fee_assessment(&missing, id, amount),
        Err("native execution has no fee assessment member")
    ));

    let mut omitted = ledger.clone();
    let member = omitted
        .fee_posting_inputs
        .remove(other)
        .expect("native member");
    omitted.fills.remove(&member.record_id);
    omitted.postings.remove(other);
    assert!(matches!(
        view.check_recorded_fee_assessment(&omitted, id, amount)
            .expect("independent final executed quantity remains")
            .verdict,
        Verdict::Refuted { .. }
    ));

    let mut duplicated = ledger.clone();
    let mut member = input.clone();
    member.posting_id = "duplicate-native-execution-fee".to_owned();
    duplicated
        .postings
        .insert(member.posting_id.clone(), ledger.postings[id].clone());
    duplicated
        .fee_posting_inputs
        .insert(member.posting_id.clone(), member);
    assert!(matches!(
        view.check_recorded_fee_assessment(&duplicated, id, amount),
        Err("duplicate or foreign native fee assessment member")
    ));

    let mut foreign = ledger.clone();
    foreign
        .fee_posting_inputs
        .get_mut(other)
        .expect("native member")
        .record_id = "unrelated-native-execution".to_owned();
    assert!(matches!(
        view.check_recorded_fee_assessment(&foreign, id, amount),
        Err("missing native fill")
    ));

    let mut role_swap = ledger.clone();
    let statement = &mut role_swap
        .order_fee_statements
        .get_mut(&input.order_id)
        .expect("original order assessment")[0]
        .0;
    statement.fees = vec![
        (view::TermRole::Maker, exact::num::Q::one()),
        (view::TermRole::Taker, exact::num::Q::one().neg()),
    ];
    assert!(
        matches!(
            view.check_recorded_fee_assessment(&role_swap, id, amount)
                .expect("retained statement identity")
                .verdict,
            Verdict::Refuted { .. }
        ),
        "equal combined fees cannot mask unequal maker and taker assessments"
    );

    let mut no_source = ledger.clone();
    let occurrence_id = no_source.order_fee_statements[&input.order_id][0]
        .0
        .occurrence_id;
    no_source.occurrence_sources.remove(&occurrence_id);
    assert!(matches!(
        view.check_recorded_fee_assessment(&no_source, id, amount),
        Err("missing retained native order fee statement")
    ));

    let mut premature = ledger.clone();
    premature
        .order_fee_statements
        .get_mut(&input.order_id)
        .expect("native order history")[0]
        .0
        .updated_at = codec::num::parse_rfc3339(
        "kalshi",
        orders["payload"]["orders"][0]["created_time"]
            .as_str()
            .expect("original native order creation clock"),
    )
    .expect("native creation clock");
    assert!(matches!(
        view.check_recorded_fee_assessment(&premature, id, amount),
        Err("native order fee statement predates an execution")
    ));

    let retained_ledger = ledger.clone();
    let retained_id = id.clone();
    let retained_amount = amount.clone();
    let mut exception = view
        .venue_terms()
        .values()
        .find(|term| term.id == "kalshi.order_fee_assessment")
        .expect("original issuer authority")
        .clone();
    exception.id = "adverse-unresolved-issuer-exception".to_owned();
    exception.scope.when.push(view::TermCondition {
        term: "assessment_class".to_owned(),
        values: vec!["different-class".to_owned()],
    });
    view.apply(
        3,
        Stamp {
            wall_ns: 3,
            monotonic_ns: 3,
        },
        &view::Event::VenueTermDeclared(exception),
    );
    assert!(
        matches!(
            view.check_recorded_fee_assessment(&retained_ledger, &retained_id, &retained_amount),
            Err("missing retained issuer order fee authority")
        ),
        "an unresolved more-specific source scope cannot authorize the broad default"
    );
}
