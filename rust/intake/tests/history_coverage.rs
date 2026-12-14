//! Controls for the production request-lineage compiler, using the real published PMUS grammar.
//! The records are constructed controls, not claimed observations from a private live account.

#[path = "history_coverage/wallets.rs"]
mod wallets;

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
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms()
        .expect("published declarations and retained source bytes");
    assert!(fold.take(&balance(1)).decode_error.is_none());
    fold
}

/// The balance the active completion binds, by the cut of its receipt.
fn anchor(fold: &Fold) -> Option<u64> {
    fold.view()
        .account("polymarket-us", "coverage-control", &codec::num::usd_asset())
        .expect("ledger")
        .cash_anchor(None)
}

fn established(fold: &Fold) -> bool {
    matches!(
        fold.view().check_inception_cash(
            fold.view().account("polymarket-us", "coverage-control", &codec::num::usd_asset())
                .expect("ledger")
        ),
        Verdict::Established { .. }
    )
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
    assert!(matches!(fold.view().check_account_conservation("polymarket-us", "coverage-control"), Verdict::Established { .. }),
        "cash={cash}, positions_missing={}, positions_history={}, positions_conflict={}, inventory={:?}, covered={:?}, required={}, observed={}, sources={}, retained={}",
        matches!(position_check, Verdict::Rejected { reason: RejectReason::AttestationMissing }),
        matches!(position_check, Verdict::Rejected { reason: RejectReason::IncompleteHistory }),
        matches!(position_check, Verdict::Rejected { reason: RejectReason::AccountConflict }),
        positions.inventory_cut, positions.covered_inventory_cut, positions.required.len(), positions.coverage.len(), positions.coverage_sources.len(),
        positions.coverage_sources.iter().all(|source| fold.view().has_retained_source(source)));
    assert_eq!(positions.inventory_cut, Some(5));
    assert_eq!(positions.covered_inventory_cut, Some(5));
    assert!(!positions.coverage_sources.is_empty());
    assert!(fold
        .view()
        .account_conservation_obligations("polymarket-us", "coverage-control")
        .is_empty());
    let asset = codec::num::usd_asset();
    let environment = |seq| {
        frame(
            seq,
            "capture",
            "session/environment",
            Direction::In,
            json!({
                "schema":1, "origin":"polymarket-us", "account":"coverage-control",
                "host":"api.polymarket.us", "authenticated":true, "tls_verified":true, "channel":"rest/balances"
            }),
        )
    };
    assert!(intake::admission::funding_basis(fold.view(), &asset).is_err());
    assert!(fold.take(&environment(6)).decode_error.is_none());
    let fingerprint = intake::admission::funding_basis_sha256(fold.view(), &asset).unwrap();
    let mut other = balance(7);
    if let Record::Frame { account, .. } = &mut other.record {
        *account = "independent".into();
    }
    assert!(fold.take(&other).decode_error.is_none());
    let basis = intake::admission::funding_basis(fold.view(), &asset).unwrap();
    assert_eq!(basis.len(), 1);
    assert_eq!(basis[0].account, "coverage-control");
    assert_eq!(
        intake::admission::funding_basis_sha256(fold.view(), &asset).unwrap(),
        fingerprint
    );
    let mut linked = fold.view().clone();
    let recourse = |pool: &str, liable: &str| view::Event::AccountEvidence {
        origin: "polymarket-us".into(),
        account: pool.into(),
        asset: asset.clone(),
        fact: view::AccountFact::Recourse {
            origin: "polymarket-us".into(),
            account: liable.into(),
            asset: asset.clone(),
        },
    };
    let stamp = view::Stamp {
        wall_ns: 1_797_034_000_000_000_008,
        monotonic_ns: 8,
    };
    linked.apply(8, stamp, &recourse("independent", "coverage-control"));
    assert_eq!(
        intake::admission::funding_basis_sha256(&linked, &asset).unwrap(),
        fingerprint
    );
    linked.apply(9, stamp, &recourse("coverage-control", "independent"));
    assert!(intake::admission::funding_basis(&linked, &asset).is_err());
    assert!(matches!(
        linked.check_funded(
            "polymarket-us",
            "coverage-control",
            &asset,
            &exact::num::Q::zero()
        ),
        exact::funding::Funded::Invalid { .. }
    ));
    fold.view_mut().apply(
        8,
        stamp,
        &view::Event::WordStated {
            acting: vec!["polymarket-us".into()],
        },
    );
    let decision = Envelope {
        seq: Seq(9),
        stamp: balance(9).stamp,
        record: Record::EconomicDecision {
            cut: Seq(8),
            schema: tape::record::ECONOMIC_INLINE_SCHEMA,
            payload: b"{}".to_vec(),
        },
    };
    assert!(fold.take(&decision).decode_error.is_none());
    assert_eq!(fold.view().decision_receipt(), Some((9, 8)));
    let mut restarted = fold.view().clone();
    restarted.retire_all_session_books();
    assert_eq!(restarted.decision_receipt(), None);
    let ledger = restarted
        .account("polymarket-us", "coverage-control", &asset)
        .unwrap();
    assert!(intake::clearing::domain(&restarted, ledger).is_err());
    assert!(restarted
        .keeper_coverage(&ledger.origin, &ledger.account, &asset)
        .total
        .is_none());
    // A later balance equal to the bound one with no posting since leaves the bound one in
    // force: the pool still funds, and the history still binds the first balance, not this one.
    assert!(fold.take(&balance(10)).decode_error.is_none());
    assert!(intake::admission::funding_basis(fold.view(), &asset).is_ok());
    assert_eq!(anchor(&fold), Some(1));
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
        3
    );
    assert!(position
        .attestation
        .as_ref()
        .expect("attestation")
        .qty
        .is_zero());
    assert_eq!(positions.inventory_cut, Some(5));
    // A zero fee charged on an order the desk did not send stands as the venue states it (Owen's
    // rule, room #2399): it asks for no applicable fee term, and each such posting is established
    // at its stated amount.
    assert!(!fold.view().account_conservation_obligations("polymarket-us", "coverage-control").iter().any(|need|
        matches!(&need.required, view::ConservationRequirement::ApplicablePostingTerm { posting_id, .. }
            if posting_id.split_once(':').is_some_and(|(kind, _)| kind == "trade_f"))));
    let ledger = fold
        .view()
        .account("polymarket-us", "coverage-control", &codec::num::usd_asset())
        .expect("ledger");
    let fees: Vec<String> = ledger.order_fee_inputs.keys().cloned().collect();
    assert!(!fees.is_empty());
    for id in &fees {
        assert!(matches!(
            fold.view().check_cash_posting(
                "polymarket-us",
                "coverage-control",
                &codec::num::usd_asset(),
                id
            ),
            Verdict::Established { .. }
        ));
    }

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
    for record in [
        request(2, 1, None),
        page(3, "next", false),
        request(4, 2, Some("next")),
        page(5, "", true),
    ] {
        let result = fold.take(&record);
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
    assert_eq!(
        completion.sources.len(),
        6,
        "keeper attestation, governing scope and two request/response pairs"
    );
    assert!(completion
        .sources
        .iter()
        .all(|source| fold.view().has_retained_source(source)));
    // This establishes one coordinate's complete recorded history, not a position inventory or
    // an unrelated cash/posting law. The whole-account gate remains stricter.
    assert!(!matches!(
        fold.view()
            .check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
    assert!(fold.take(&balance(6)).decode_error.is_none());
    assert!(
        established(&fold),
        "the same balance at a new cut, with no posting since, leaves the bound one established"
    );
    assert_eq!(anchor(&fold), Some(1), "and it is still the first balance that is bound");
    for record in [
        request(7, 1, None),
        page(8, "next", false),
        request(9, 2, Some("next")),
        page(10, "", true),
    ] {
        fold.take(&record);
    }
    assert_eq!(
        anchor(&fold),
        Some(1),
        "replaying the same acquisition identity cannot move its attestation binding"
    );
}

fn walk(cut: u64, id: &str, page_no: u64, cursor: Option<&str>) -> Envelope {
    let mut record = request(cut, page_no, cursor);
    if let Record::Frame { payload, .. } = &mut record.record {
        let mut v: serde_json::Value = serde_json::from_slice(payload).unwrap();
        v["walk_id"] = json!(id);
        if let Some(raw) = cursor {
            let mut encoded = String::new();
            for b in raw.bytes() {
                if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
                    encoded.push(char::from(b));
                } else {
                    encoded.push_str(&format!("%{b:02X}"));
                }
            }
            v["target"] = json!(format!(
                "/v1/portfolio/activities?limit=100&cursor={encoded}"
            ));
        }
        *payload = serde_json::to_vec(&v).unwrap();
    }
    record
}

#[test]
fn replacement_cannot_erase_offsetting_postings_or_restore_a_superseded_walk() {
    let mut fold = fold_with_sources();
    let transfer = |direction: &str| {
        json!({"type":format!("ACTIVITY_TYPE_ACCOUNT_{direction}"),"accountBalanceChange":{
        "transactionId":direction,"amount":{"value":"1.00"},"status":"ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED","updateTime":"2026-12-01T00:00:00Z"}})
    };
    let full = |cut| {
        frame(
            cut,
            "polymarket-us",
            "rest/activities",
            Direction::In,
            json!({"activities":[transfer("DEPOSIT"),transfer("WITHDRAWAL")],"eof":true,"nextCursor":""}),
        )
    };
    for (cut, id, omitted, expected) in [
        (2, "A", false, true),
        (4, "B", true, false),
        (6, "A", false, false),
        (8, "C", false, true),
    ] {
        assert!(fold.take(&walk(cut, id, 1, None)).decode_error.is_none());
        let response = if omitted {
            page(cut + 1, "", true)
        } else {
            full(cut + 1)
        };
        let result = fold.take(&response);
        assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
        assert_eq!(established(&fold), expected, "{id} at {cut}");
    }
    fold.take(&walk(10, "C", 1, None));
    assert!(fold.take(&page(11, "", true)).decode_error.is_some());
    assert!(!established(&fold));
}

#[test]
fn only_streams_witnessing_inception_require_query_free_base_paths() {
    let mut profile: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../../rows/sources/kalshi.json")).unwrap();
    let index = profile["terms"]
        .as_array()
        .unwrap()
        .iter()
        .position(|term| term["id"] == "kalshi.cash_history_streams")
        .unwrap();
    let load = |doc: &serde_json::Value| {
        let mut fold = Fold::declared().expect("checked-in declarations");
        fold.load_venue_terms_bytes(&serde_json::to_vec(doc).unwrap())?;
        let at = codec::num::parse_rfc3339("kalshi", "2026-12-13T00:00:00Z").unwrap();
        Ok::<_, codec::DecodeError>(
            fold.view()
                .cash_history_spec("kalshi", &at)
                .unwrap()
                .clone(),
        )
    };
    let original = load(&profile).unwrap();
    assert!(!original.supports_genesis_from_api);
    profile["terms"][index]["rule"]["supports_genesis_from_api"] = json!(true);
    let enabled = load(&profile).unwrap();
    assert!(enabled.supports_genesis_from_api);
    assert_eq!(
        enabled.unfiltered_paths["rest/positions"],
        "/trade-api/v2/portfolio/positions?settlement_status=all"
    );
    assert_eq!(enabled.unfiltered_paths, original.unfiltered_paths);

    for field in ["balance_stream", "position_inventory_stream"] {
        let mut witness = profile.clone();
        witness["terms"][index]["rule"][field] = json!("rest/positions");
        assert_eq!(
            load(&witness).unwrap_err().detail,
            "inception forbids query filters on rest/positions"
        );
    }
    let mut filtered = profile.clone();
    filtered["terms"][index]["rule"]["unfiltered_paths"]["rest/fills"] =
        json!("/trade-api/v2/portfolio/fills?ticker=ONE");
    assert_eq!(
        load(&filtered).unwrap_err().detail,
        "inception forbids query filters on rest/fills"
    );
    profile["terms"][index]["rule"]["unfiltered_paths"]["rest/positions"] =
        json!("positions?settlement_status=all");
    assert_eq!(
        load(&profile).unwrap_err().detail,
        "history requires an absolute path"
    );
}

#[test]
fn live_and_archive_walks_reconcile_overlapping_kalshi_fills_once() {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().unwrap();
    let asset = codec::num::usd_asset();
    let mut cut = 1;
    let mut observed = Vec::new();
    for (channel, path) in [
        ("rest/fills", "/trade-api/v2/portfolio/fills"),
        ("rest/historical_fills", "/trade-api/v2/historical/fills"),
    ] {
        let mut cursor = None::<String>;
        for page_no in 1..=2 {
            let mut target = format!("{path}?limit=200");
            if let Some(key) = &cursor {
                target.push_str(&format!("&cursor={key}"));
            }
            let req = frame(
                cut,
                "capture",
                "history/request",
                Direction::Out,
                json!({
                    "schema":1, "origin":"kalshi", "channel":channel, "target":target,
                    "base_path":path, "cursor":cursor, "cursor_param":"cursor", "limit":200,
                    "walk_id":channel, "page":page_no
                }),
            );
            assert!(fold.take(&req).decode_error.is_none());
            cut += 1;
            // Replay an overlap by making the same originals visible on
            // both sides of the archive move.
            let bytes = evidence::read(&format!(
                "20261205T0700Z/kalshi/portfolio_fills_p{page_no}.json"
            ));
            let body: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            cursor = body["cursor"].as_str().map(str::to_owned);
            let mut receipt = frame(cut, "kalshi", channel, Direction::In, json!(null));
            if let Record::Frame { payload, .. } = &mut receipt.record {
                *payload = bytes;
            }
            let result = fold.take(&receipt);
            assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
            cut += 1;
            let ledger = fold
                .view()
                .account("kalshi", "coverage-control", &asset)
                .unwrap();
            assert_eq!(ledger.completed_streams.contains(channel), page_no == 2);
            assert!(ledger.active_inception_completion.is_none());
            if page_no == 2 {
                assert_eq!(ledger.fills.len(), 208);
                observed.push(
                    ledger
                        .postings
                        .iter()
                        .map(|(id, p)| (id.clone(), p.amount.clone()))
                        .collect::<Vec<_>>(),
                );
            }
        }
    }
    assert!(observed[0] == observed[1]);
}

#[test]
fn both_native_activity_walks_agree_on_every_aggressor_execution() {
    fn executions(
        cap: &str,
        limit: serde_json::Value,
        pages: usize,
    ) -> std::collections::BTreeMap<(String, String), serde_json::Value> {
        let manifest: serde_json::Value =
            serde_json::from_slice(&evidence::read(&format!("{cap}/manifest.json"))).unwrap();
        let mut seen = std::collections::BTreeMap::new();
        let mut count = 0;
        for entry in manifest["entries"].as_array().unwrap() {
            if entry["path"] != "/v1/portfolio/activities" || entry["params"]["limit"] != limit {
                continue;
            }
            count += 1;
            let bytes = evidence::read(&format!("{cap}/{}", entry["file"].as_str().unwrap()));
            let page: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            for activity in page["activities"].as_array().unwrap() {
                let trade = &activity["trade"];
                if trade["isAggressor"] == true {
                    let execution = &trade["aggressorExecution"];
                    let key = (
                        execution["order"]["id"].as_str().unwrap().to_owned(),
                        execution["id"].as_str().unwrap().to_owned(),
                    );
                    assert!(seen.insert(key, execution.clone()).is_none());
                }
            }
        }
        assert_eq!(count, pages);
        seen
    }
    let first = executions("20261205T0700Z", json!(100), 15);
    let second = executions("20261205T073848Z", json!(null), 71);
    assert_eq!(first.len(), 244);
    assert_eq!(
        first
            .keys()
            .map(|(order, _)| order)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        203
    );
    assert!(first == second);
}

#[test]
fn original_pages_and_manifest_bind_history_but_not_all_fee_causes() {
    // Re-encode the request envelope from its retained path + parameters.
    // Response bytes are originals. This is not a production session attestation.
    let cap = "20261205T0700Z";
    let manifest: serde_json::Value =
        serde_json::from_slice(&evidence::read(&format!("{cap}/manifest.json"))).unwrap();
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().unwrap();
    let mut bal = balance(1);
    if let Record::Frame { payload, .. } = &mut bal.record {
        *payload = evidence::read(&format!("{cap}/pmus/account_balances.json"));
    }
    assert!(fold.take(&bal).decode_error.is_none());
    let mut count = 0;
    for entry in manifest["entries"].as_array().unwrap() {
        if entry["path"] != "/v1/portfolio/activities" || entry["params"]["limit"] != 100 {
            continue;
        }
        count += 1;
        let req = walk(
            count * 2,
            "recorded",
            count,
            entry["params"]["cursor"].as_str(),
        );
        let mut response = page(count * 2 + 1, "", true);
        if let Record::Frame { payload, .. } = &mut response.record {
            *payload = evidence::read(&format!("{cap}/{}", entry["file"].as_str().unwrap()));
        }
        for record in [req, response] {
            let result = fold.take(&record);
            assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
        }
    }
    assert_eq!(count, 15);
    let ledger = fold
        .view()
        .account(
            "polymarket-us",
            "coverage-control",
            &codec::num::usd_asset(),
        )
        .unwrap();
    assert_eq!(ledger.postings.len(), 2676);
    assert!(
        ledger.active_inception_completion.is_some(),
        "missing independent walk witness"
    );
    assert_eq!(ledger.postings.len() - ledger.posting_terms.len(), 244);
    assert!(!matches!(
        fold.view()
            .check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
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
    assert!(broken
        .take(&request(4, 2, Some("different")))
        .decode_error
        .is_some());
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

    let mut missing_source = Fold::declared().expect("checked-in declarations");
    missing_source
        .load_venue_terms_bytes(include_bytes!("../../../rows/sources/polymarket-us.json"))
        .expect("declarations only");
    missing_source.take(&balance(1));
    // The run lacks the document the cash-history declaration cites, so the walk is refused,
    // with the declaration and the document as its witness: it is never dropped quietly.
    let refused = missing_source
        .take(&request(2, 1, None))
        .decode_error
        .expect("a walk whose governing document the run lacks is refused");
    assert_eq!(
        (
            refused.origin.as_str(),
            refused.channel.as_str(),
            refused.detail.as_str()
        ),
        (
            "capture",
            "history/request",
            "cash-history declaration pmus.cash_history_streams cites a governing document this \
             run does not retain: governing-document/pmus_portfolio_overview \
             57d60cb36c51139f35f25f49c96719003debfe10998617a3b653452ec002d138"
        )
    );
    missing_source.take(&page(3, "", true));
    assert!(!established(&missing_source));
    assert!(matches!(
        missing_source.view().check_inception_cash(
            missing_source.view().account("polymarket-us", "coverage-control", &codec::num::usd_asset())
                .expect("ledger")
        ),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
}
