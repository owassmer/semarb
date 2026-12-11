//! Controls for the production request-lineage compiler, using the real published PMUS grammar.
//! The records are constructed controls, not claimed observations from a private live account.

use exact::certificate::{RejectReason, Verdict};
use intake::Fold;
use serde_json::json;
use tape::clock::Stamp;
use tape::record::{Direction, Envelope, Record, Seq};

fn frame(
    cut: u64,
    origin: &str,
    channel: &str,
    direction: Direction,
    value: serde_json::Value,
) -> Envelope {
    Envelope {
        seq: Seq(cut),
        stamp: Stamp {
            wall_ns: 1_797_034_000_000_000_000 + cut,
            monotonic_ns: cut,
        },
        record: Record::Frame {
            stream_id: 7,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            account: "coverage-control".to_owned(),
            direction,
            kind: 200,
            payload: serde_json::to_vec(&value).expect("JSON"),
        },
    }
}

fn balance(cut: u64) -> Envelope {
    frame(
        cut,
        "polymarket-us",
        "rest/balances",
        Direction::In,
        json!({"balances":[{"currency":"USD","currentBalance":"0","buyingPower":"0"}]}),
    )
}

fn request(cut: u64, page: u64, cursor: Option<&str>) -> Envelope {
    let target = match cursor {
        None => "/v1/portfolio/activities?limit=100".to_owned(),
        Some(cursor) => format!("/v1/portfolio/activities?limit=100&cursor={cursor}"),
    };
    frame(
        cut,
        "capture",
        "history/request",
        Direction::Out,
        json!({
            "schema":1,"origin":"polymarket-us","channel":"rest/activities","base_path":"/v1/portfolio/activities",
            "target":target,"cursor":cursor,"cursor_param":"cursor","limit":100,
            "walk_id":"constructed-complete-walk-1","page":page,
        }),
    )
}

fn page(cut: u64, next: &str, eof: bool) -> Envelope {
    frame(
        cut,
        "polymarket-us",
        "rest/activities",
        Direction::In,
        json!({"activities":[],"nextCursor":next,"eof":eof}),
    )
}

fn inventory_request(cut: u64) -> Envelope {
    let mut request = request(cut, 1, None);
    if let Record::Frame { payload, .. } = &mut request.record {
        let mut value: serde_json::Value = serde_json::from_slice(payload).expect("JSON");
        value["channel"] = json!("rest/positions");
        value["base_path"] = json!("/v1/portfolio/positions");
        value["target"] = json!("/v1/portfolio/positions?limit=100");
        value["walk_id"] = json!("constructed-complete-position-inventory-1");
        *payload = serde_json::to_vec(&value).expect("JSON");
    }
    request
}

fn trade(id: &str, intent: &str) -> serde_json::Value {
    json!({"type":"ACTIVITY_TYPE_TRADE","trade":{
        "marketSlug":"constructed-position-control","isAggressor":true,"qtyDecimal":"1","price":{"value":"0.50"},
        "cost":{"value":"0.50"},"aggressor":{"intent":intent},
        "aggressorExecution":{"id":id,"order":{"id":format!("order-{id}")},
            "commissionNotionalCollected":{"value":"0"},"transactTime":"2026-12-01T00:00:00Z"}
    }})
}

fn fold_with_sources() -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("published declarations and retained source bytes");
    assert!(fold.take(&balance(1)).decode_error.is_none());
    fold
}

fn established(fold: &Fold) -> bool {
    matches!(
        fold.view()
            .account(
                "polymarket-us",
                "coverage-control",
                &codec::num::usd_asset()
            )
            .expect("ledger")
            .check_inception_cash(),
        Verdict::Established { .. }
    )
}

fn retained_history_record(kind: &[u8], record: &Envelope) -> exact::schema::SourceVersion {
    let Record::Frame {
        account, payload, ..
    } = &record.record
    else {
        panic!("constructed history control must be a native frame");
    };
    let digest = view::source::sha256_digest(payload);
    let digest_text = String::from_utf8(digest.lower_hex()).expect("SHA-256 hex");
    let name = format!("polymarket-us/{account}/rest/activities/{digest_text}");
    exact::schema::SourceVersion {
        source: exact::name::Source::of(exact::name::Scoped::of(kind, name.as_bytes())),
        digest,
    }
}

fn retained_native_record(record: &Envelope) -> exact::schema::SourceVersion {
    let Record::Frame {
        origin,
        channel,
        account,
        payload,
        ..
    } = &record.record
    else {
        panic!("constructed observation control must be a native frame");
    };
    codec::accounting::native_document(origin, channel, account, payload)
        .version()
        .clone()
}

#[test]
fn complete_native_empty_portfolio_and_history_establish_a_whole_account() {
    let mut fold = fold_with_sources();
    let inventory = frame(
        3,
        "polymarket-us",
        "rest/positions",
        Direction::In,
        json!({"positions":{},"nextCursor":"","eof":true}),
    );
    let original_inventory_cut = inventory.seq.0;
    for record in [
        inventory_request(2),
        inventory,
        request(4, 1, None),
        page(5, "", true),
    ] {
        let result = fold.take(&record);
        assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    }
    let cash = established(&fold);
    let position_check = fold
        .view()
        .check_account_positions("polymarket-us", "coverage-control");
    let positions = fold
        .view()
        .account_positions("polymarket-us", "coverage-control")
        .expect("source-declared empty inventory");
    assert!(
        matches!(
            fold.view()
                .check_account_conservation("polymarket-us", "coverage-control"),
            Verdict::Established { .. }
        ),
        "cash={cash}, positions_missing={}, positions_history={}, positions_conflict={}, inventory={:?}, covered={:?}, required={}, observed={}, sources={}, retained={}",
        matches!(
            position_check,
            Verdict::Rejected {
                reason: RejectReason::AttestationMissing
            }
        ),
        matches!(
            position_check,
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ),
        matches!(
            position_check,
            Verdict::Rejected {
                reason: RejectReason::AccountConflict
            }
        ),
        positions.inventory_cut,
        positions.covered_inventory_cut,
        positions.required.len(),
        positions.coverage.len(),
        positions.coverage_sources.len(),
        positions
            .coverage_sources
            .iter()
            .all(|source| fold.view().has_retained_source(source))
    );
    assert_eq!(positions.inventory_cut, Some(original_inventory_cut));
    assert_eq!(
        positions.covered_inventory_cut,
        Some(original_inventory_cut)
    );
    assert!(
        fold.view().cut_u64() > original_inventory_cut,
        "later history completion must not re-date the native inventory observation"
    );
    assert!(!positions.coverage_sources.is_empty());
    assert!(
        fold.view()
            .account_conservation_obligations("polymarket-us", "coverage-control")
            .is_empty()
    );
}

#[test]
fn complete_inventory_covers_zero_closed_positions_and_later_ambiguous_law_revokes_admission() {
    let mut fold = fold_with_sources();
    let inventory = frame(
        3,
        "polymarket-us",
        "rest/positions",
        Direction::In,
        json!({"positions":{},"nextCursor":"","eof":true}),
    );
    let original_inventory_cut = inventory.seq.0;
    let activity = frame(
        5,
        "polymarket-us",
        "rest/activities",
        Direction::In,
        json!({
            "activities":[trade("buy-control", "ORDER_INTENT_BUY_LONG"),trade("sell-control", "ORDER_INTENT_SELL_LONG")],
            "nextCursor":"","eof":true
        }),
    );
    for record in [
        inventory_request(2),
        inventory,
        request(4, 1, None),
        activity,
    ] {
        assert!(fold.take(&record).decode_error.is_none());
    }
    assert!(matches!(
        fold.view()
            .check_account_positions("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
    let positions = fold
        .view()
        .account_positions("polymarket-us", "coverage-control")
        .expect("positions");
    let position = positions
        .positions
        .values()
        .next()
        .expect("closed native instrument");
    assert_eq!(
        position
            .attestation
            .as_ref()
            .expect("issuer zero inventory assertion")
            .cut,
        original_inventory_cut
    );
    assert!(
        position
            .attestation
            .as_ref()
            .expect("attestation")
            .qty
            .is_zero()
    );
    assert_eq!(positions.inventory_cut, Some(original_inventory_cut));
    assert_eq!(
        positions.covered_inventory_cut,
        Some(original_inventory_cut)
    );
    // The issuer's historical assessment establishes the two recorded zero charges. It does
    // not turn an unavailable published schedule into a general zero-fee execution law.
    let ledger = fold
        .view()
        .account(
            "polymarket-us",
            "coverage-control",
            &codec::num::usd_asset(),
        )
        .expect("constructed account");
    for id in ["trade_f:buy-control", "trade_f:sell-control"] {
        let amount = &ledger.postings[id].amount;
        assert!(amount.is_zero());
        assert!(!matches!(
            fold.view().check_recorded_fee(ledger, id),
            Ok(Verdict::Established { .. })
        ));
        let assessment = fold
            .view()
            .check_recorded_fee_assessment(ledger, id, amount)
            .expect("source-bound original issuer assessment");
        assert!(matches!(
            assessment.basis,
            view::FeeAssessmentBasis::IssuerStatement { .. }
        ));
        assert!(matches!(assessment.verdict, Verdict::Established { .. }));
        let changed = fold
            .view()
            .check_recorded_fee_assessment(ledger, id, &exact::num::Q::one())
            .expect("same issuer assessment scope");
        assert!(matches!(changed.verdict, Verdict::Refuted { .. }));
    }
    assert!(matches!(
        fold.view()
            .check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));

    let mut competing = fold
        .view()
        .venue_terms()
        .get(&(
            "polymarket-us".to_owned(),
            "pmus.execution_position".to_owned(),
        ))
        .expect("source-backed position law")
        .clone();
    competing.id = "constructed-competing-position-law".to_owned();
    fold.view_mut().apply(
        6,
        view::Stamp {
            wall_ns: 1_797_034_000_000_000_006,
            monotonic_ns: 6,
        },
        &view::Event::VenueTermDeclared(competing),
    );
    assert!(
        matches!(
            fold.view()
                .check_account_positions("polymarket-us", "coverage-control"),
            Verdict::Rejected {
                reason: RejectReason::PostingTermMissing
            }
        ),
        "a cached application cannot survive newly ambiguous applicable law"
    );
}

#[test]
fn source_scope_and_unbroken_request_cursor_chain_establish_cash_coverage() {
    let mut fold = fold_with_sources();
    let records = [
        request(2, 1, None),
        page(3, "next", false),
        request(4, 2, Some("next")),
        page(5, "", true),
    ];
    for record in &records {
        let result = fold.take(record);
        assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    }
    assert!(established(&fold));
    let ledger = fold
        .view()
        .account(
            "polymarket-us",
            "coverage-control",
            &codec::num::usd_asset(),
        )
        .expect("ledger");
    let completion = ledger
        .inception_completions
        .values()
        .next()
        .expect("source-backed completion");
    assert_eq!(completion.attestation_cut, 1);
    assert_eq!(completion.first_received_cut, 5);
    let scopes: Vec<_> = fold
        .view()
        .venue_terms()
        .values()
        .filter(|declaration| {
            declaration.origin == "polymarket-us"
                && matches!(
                    &declaration.rule,
                    view::VenueTermRule::CashHistoryStreams(_)
                )
        })
        .collect();
    assert_eq!(scopes.len(), 1);
    let scope = codec::accounting::retained_governing_source(fold.view(), scopes[0])
        .expect("original governing scope");
    // Scope is cited by the complete acquisition and by its binding to this attestation.
    // Every response also retains its native identity, distinct from its traversal receipt.
    let mut expected_sources = vec![retained_native_record(&balance(1)), scope.clone(), scope];
    for pair in records.as_chunks::<2>().0 {
        expected_sources.push(retained_history_record(b"history-request", &pair[0]));
        expected_sources.push(retained_history_record(b"history-response", &pair[1]));
        expected_sources.push(retained_native_record(&pair[1]));
    }
    let mut unmatched = completion.sources.clone();
    for source in expected_sources {
        let index = unmatched
            .iter()
            .position(|found| found == &source)
            .expect("completion retains this exact original source identity and digest");
        unmatched.remove(index);
    }
    assert!(
        unmatched.is_empty(),
        "no unrelated source can replace an original request, response or scope"
    );
    assert!(
        completion
            .sources
            .iter()
            .all(|source| fold.view().has_retained_source(source))
    );
    // This establishes one coordinate's complete recorded history, not a position inventory or
    // an unrelated cash/posting law. The whole-account gate remains stricter.
    assert!(!matches!(
        fold.view()
            .check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
    assert!(fold.take(&balance(6)).decode_error.is_none());
    assert!(
        !established(&fold),
        "same numeric balance at a new cut needs renewed coverage"
    );
    for record in [
        request(7, 1, None),
        page(8, "next", false),
        request(9, 2, Some("next")),
        page(10, "", true),
    ] {
        fold.take(&record);
    }
    assert!(
        !established(&fold),
        "replaying the same acquisition identity cannot refresh its attestation binding"
    );
}

#[test]
fn eof_filtered_requests_missing_pages_and_missing_source_cannot_establish_inception() {
    let mut eof_only = fold_with_sources();
    let mut eof = page(2, "", true);
    if let Record::Frame { kind, .. } = &mut eof.record {
        *kind = codec::FRAME_KIND_HISTORY_COMPLETE;
    }
    assert!(eof_only.take(&eof).decode_error.is_none());
    assert!(!established(&eof_only));

    let mut broken = fold_with_sources();
    broken.take(&request(2, 1, None));
    broken.take(&page(3, "next", false));
    assert!(
        broken
            .take(&request(4, 2, Some("different")))
            .decode_error
            .is_some()
    );
    broken.take(&page(5, "", true));
    assert!(!established(&broken));

    let mut filtered = fold_with_sources();
    let mut filtered_request = request(2, 1, None);
    if let Record::Frame { payload, .. } = &mut filtered_request.record {
        let mut value: serde_json::Value = serde_json::from_slice(payload).expect("JSON");
        value["target"] = json!("/v1/portfolio/activities?limit=100&types=ACTIVITY_TYPE_TRADE");
        *payload = serde_json::to_vec(&value).expect("JSON");
    }
    assert!(filtered.take(&filtered_request).decode_error.is_some());
    filtered.take(&page(3, "", true));
    assert!(!established(&filtered));

    let mut missing_source = Fold::new();
    missing_source
        .load_venue_terms_bytes(include_bytes!("../../../rows/sources/polymarket-us.json"))
        .expect("declarations only");
    missing_source.take(&balance(1));
    missing_source.take(&request(2, 1, None));
    missing_source.take(&page(3, "", true));
    assert!(!established(&missing_source));
    assert!(matches!(
        missing_source
            .view()
            .account(
                "polymarket-us",
                "coverage-control",
                &codec::num::usd_asset()
            )
            .expect("ledger")
            .check_inception_cash(),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
}
