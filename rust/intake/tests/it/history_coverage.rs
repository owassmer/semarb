//! Controls for the production request-lineage compiler, using the real published PMUS grammar.
//! The records are constructed controls, not claimed observations from a private live account.

#[path = "../history_coverage/wallets.rs"]
mod wallets;

use exact::certificate::Verdict;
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
        json!({"balances":[{"currency":"USD","currentBalance":"0","buyingPower":"0","marginRequirement":"0"}]}),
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
    opened(Fold::declared().expect("checked-in declarations"))
}

fn opened(mut fold: Fold) -> Fold {
    fold.load_default_venue_terms()
        .expect("published declarations and retained source bytes");
    // Custody of the origin begins before anything the venue states for the account: its
    // trading inception (ACCEPTANCE B2).
    let custody = Envelope {
        seq: Seq(0),
        stamp: Stamp {
            wall_ns: 1_797_034_000_000_000_000,
            monotonic_ns: 0,
        },
        record: Record::Word {
            said: "custody".into(),
            at: "2026-12-12T00:00:00Z".into(),
            given_in: "control".into(),
            acting: vec!["polymarket-us".into()],
            withdrawn_bound: None,
        },
    };
    assert!(fold.take(&custody).decode_error.is_none());
    assert!(fold.take(&balance(1)).decode_error.is_none());
    fold
}

/// The control account's cash verdict under the conservation law from trading inception
/// (ACCEPTANCE B2).
fn established(fold: &Fold) -> bool {
    let ledger = fold
        .view()
        .account("polymarket-us", "coverage-control", &codec::num::usd_asset())
        .expect("ledger");
    matches!(
        fold.view().check_opening_cash(ledger),
        Verdict::Established { .. }
    )
}

/// The statement the control account opens at.
fn opening(fold: &Fold) -> Option<u64> {
    let ledger = fold
        .view()
        .account("polymarket-us", "coverage-control", &codec::num::usd_asset())
        .expect("ledger");
    fold.view().opening(ledger)
}

#[test]
fn retirement_requires_the_exact_completed_walk_and_its_pin_digest_across_restart() {
    let mut fold = opened(Fold::declared_custody().unwrap().for_plane(intake::Plane::Custody));
    let inventory = frame(
        3, "polymarket-us", "rest/positions", Direction::In,
        json!({"positions":{},"nextCursor":"","eof":true}),
    );
    for record in [inventory_request(2), inventory, request(4, 1, None), page(5, "next", false)] {
        let step = fold.take(&record);
        assert!(step.decode_error.is_none(), "{:?}", step.decode_error);
        assert!(!step.transition.ops.iter().any(|op| matches!(op, view::Op::HistoryCoverage { .. })));
    }
    let mut bytes = Vec::new();
    fold.snapshot(&mut bytes).unwrap();
    let mut interrupted = Fold::resume(&bytes, None).unwrap();
    let wrong = interrupted.take(&request(6, 2, Some("wrong-cursor")));
    assert!(wrong.decode_error.is_some());
    assert!(interrupted.history_prefix("polymarket-us").is_none());
    assert!(fold.take(&request(6, 2, Some("next"))).decode_error.is_none());
    let mut last = page(7, "", true);
    if let Record::Frame { kind, .. } = &mut last.record {
        *kind = codec::FRAME_KIND_HISTORY_COMPLETE;
    }
    let step = fold.take(&last);
    assert!(step.decode_error.is_none(), "{:?}", step.decode_error);
    let (origin, through, pins) = step.transition.ops.iter().find_map(|op| {
        let view::Op::HistoryCoverage { origin, through, pins } = op else { return None };
        Some((origin.clone(), *through, *pins))
    }).expect("both native account walks completed");
    assert_eq!(through, 2, "the inventory began before the history walk");
    assert_eq!(pins, fold.view().retention_digest(&origin));
    let proof = view::custody::CatalogRetention {
        pins: fold.view().retention_pins(&origin), origin, through, custody_cut: 8, custody_chain: [3; 32],
    };
    bytes.clear();
    fold.snapshot(&mut bytes).unwrap();
    let mut resumed = Fold::resume(&bytes, None).unwrap();
    let receipt = |at: u64, issue: &view::custody::CatalogRetention| Envelope {
        seq: Seq(at), stamp: page(at, "", true).stamp, record: intake::pin::retention(issue),
    };
    let mut forged = proof.clone();
    forged.through = proof.custody_cut;
    assert!(resumed.take(&receipt(8, &forged)).decode_error.is_some());
    forged = proof.clone();
    forged.pins.push((b"polymarket-us market".to_vec(), b"not-recorded".to_vec()));
    assert!(resumed.take(&receipt(9, &forged)).decode_error.is_some());
    assert!(resumed.view().certified_through(&proof.origin).is_none());
    let delivered = resumed.take(&receipt(10, &proof));
    assert!(delivered.decode_error.is_none(), "{:?}", delivered.decode_error);
    assert_eq!(resumed.view().certified_through(&proof.origin), Some(2));
    assert!(resumed.view().check_issued(&proof).is_err());
    assert!(resumed.take(&receipt(11, &proof)).decode_error.is_some());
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
    // The account, whose custody began before both walks, is conserved from its opening
    // (ACCEPTANCE B2), and its empty native inventory is complete.
    assert!(cash);
    assert!(matches!(position_check, Verdict::Established { .. }));
    assert!(matches!(
        fold.view().check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
    // The inventory is the walk's own: received with its last page.
    assert_eq!(positions.inventory_cut, Some(3));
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
    // The gate funds the account from its opening whatever session statement follows; an
    // independent account's balance changes nothing of this one.
    assert!(fold.take(&environment(6)).decode_error.is_none());
    assert!(matches!(
        fold.view().check_funded("polymarket-us", "coverage-control", &asset, &exact::num::Q::zero()),
        exact::funding::Funded::Admits { .. }
    ));
    let mut other = balance(7);
    if let Record::Frame { account, .. } = &mut other.record {
        *account = "independent".into();
    }
    assert!(fold.take(&other).decode_error.is_none());
    assert!(matches!(
        fold.view().check_funded("polymarket-us", "coverage-control", &asset, &exact::num::Q::zero()),
        exact::funding::Funded::Admits { .. }
    ));
    let mut linked = fold.folded().clone();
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
    // Another account's recourse to this one leaves it funded; this account's recourse to one
    // whose cash is not established leaves it unfunded.
    assert!(linked.collateral_groups().is_empty());
    linked.apply(8, stamp, &recourse("independent", "coverage-control"));
    let shared = linked.collateral_groups();
    assert_eq!(shared.len(), 1);
    assert!(shared[0].contains(&("polymarket-us", "independent")));
    assert!(shared[0].contains(&("polymarket-us", "coverage-control")));
    assert!(matches!(
        linked.check_funded("polymarket-us", "coverage-control", &asset, &exact::num::Q::zero()),
        exact::funding::Funded::Admits { .. }
    ));
    let mut blocked = linked.clone();
    blocked.apply(9, stamp, &view::Event::OrderSubmitted {
        origin: "polymarket-us".into(), account: "independent".into(),
        client_order_id: "backer-hold".into(), asset: asset.clone(),
        worst_debit: exact::num::Q::one(), worst_loss: exact::num::Q::one(),
        order_intent: None, listing: None, body_sha256: None, body_bytes: 0,
        governing_term_sources: Vec::new(),
    });
    let funded = |state: &view::View| state.check_funded(
        "polymarket-us", "coverage-control", &asset, &exact::num::Q::zero(),
    );
    assert!(matches!(funded(&blocked.view), exact::funding::Funded::Invalid {
        reason: exact::funding::FundingInvalid::ReserveMissing,
    }));
    blocked.apply(10, stamp, &view::Event::OrderDispatched {
        origin: "polymarket-us".into(), account: "independent".into(),
        client_order_id: "backer-hold".into(), outcome: view::DispatchOutcome::PreSendRefused,
    });
    assert!(funded(&blocked.view) == funded(&linked.view));
    linked.apply(9, stamp, &recourse("coverage-control", "independent"));
    assert!(matches!(
        linked.check_funded(
            "polymarket-us",
            "coverage-control",
            &asset,
            &exact::num::Q::zero()
        ),
        exact::funding::Funded::Invalid { .. }
    ));
    fold.folded_mut().apply(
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
    let mut restarted = fold.folded().clone();
    let cut = restarted.cut_u64();
    restarted.apply_op(
        cut,
        view::Stamp {
            wall_ns: 0,
            monotonic_ns: 0,
        },
        &view::Op::RetireSessionBooks,
    );
    assert_eq!(restarted.decision_receipt(), None);
    let ledger = restarted
        .account("polymarket-us", "coverage-control", &asset)
        .unwrap();
    assert!(intake::clearing::domain(&restarted, ledger).is_err());
    // A run boundary drops the session's clearing environment, not the account's statements:
    // what is covered stays covered (ACCEPTANCE B2).
    assert!(
        restarted.keeper_coverage(&ledger.origin, &ledger.account, &asset)
            == fold.view().keeper_coverage(&ledger.origin, &ledger.account, &asset)
    );
    // A later balance equal to the opening with no posting since is explained by it: the pool
    // still funds, and the account still opens at the first statement after custody.
    assert!(fold.take(&balance(10)).decode_error.is_none());
    assert!(matches!(
        fold.view().check_funded("polymarket-us", "coverage-control", &asset, &exact::num::Q::zero()),
        exact::funding::Funded::Admits { .. }
    ));
    assert_eq!(opening(&fold), Some(1));
}

#[test]
fn complete_inventory_covers_zero_closed_positions() {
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
    let positions = fold
        .view()
        .account_positions("polymarket-us", "coverage-control")
        .expect("positions");
    let position = positions
        .positions
        .values()
        .next()
        .expect("closed native instrument");
    // The instrument was bought and sold before the complete empty inventory, and no inventory
    // ever listed it: no keeper attestation names it, and the positions law reads it as zero in
    // every statement. Its trades arrive after that inventory, so placing them before it takes
    // their booking time against a measured clock, which this fixture does not record: the law
    // is pending here, and the closed instrument refutes nothing.
    assert!(position.attestation.is_none());
    assert_eq!(positions.inventory_cut, Some(3));
    assert!(!matches!(
        fold.view()
            .check_account_positions("polymarket-us", "coverage-control"),
        Verdict::Refuted { .. }
    ));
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
}

#[test]
fn a_complete_inventory_zeroes_a_held_position_it_omits() {
    let mut fold = fold_with_sources();
    let inventory = |cut, positions: serde_json::Value| {
        frame(
            cut,
            "polymarket-us",
            "rest/positions",
            Direction::In,
            json!({"positions":positions,"nextCursor":"","eof":true}),
        )
    };
    let held = |fold: &Fold| {
        fold.view()
            .account_positions("polymarket-us", "coverage-control")
            .and_then(|positions| positions.positions.values().next())
            .and_then(|position| position.attestation.clone())
    };
    // The first complete inventory states two held.
    assert!(fold.take(&inventory_request(2)).decode_error.is_none());
    let first = inventory(3, json!({"constructed-position-control":{"netPositionDecimal":"2"}}));
    assert!(fold.take(&first).decode_error.is_none());
    let two = exact::num::Q::from_u64(2);
    assert!(held(&fold).is_some_and(|attested| attested.qty == two && attested.cut == 3));
    // A later complete inventory omits it: it is zero as of that walk's last page.
    let mut second = inventory_request(4);
    if let Record::Frame { payload, .. } = &mut second.record {
        let mut value: serde_json::Value = serde_json::from_slice(payload).expect("JSON");
        value["walk_id"] = json!("constructed-complete-position-inventory-2");
        *payload = serde_json::to_vec(&value).expect("JSON");
    }
    assert!(fold.take(&second).decode_error.is_none());
    let result = fold.take(&inventory(5, json!({})));
    assert!(result.decode_error.is_none(), "{:?}", result.decode_error);
    assert!(held(&fold).is_some_and(|attested| attested.qty.is_zero() && attested.cut == 5));
    assert_eq!(
        fold.view()
            .account_positions("polymarket-us", "coverage-control")
            .and_then(|positions| positions.inventory_cut),
        Some(5)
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
fn a_completed_walk_identity_replayed_with_other_pages_is_refused() {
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
    for (cut, id, omitted) in [(2, "A", false), (4, "B", true), (6, "A", false), (8, "C", false)] {
        assert!(fold.take(&walk(cut, id, 1, None)).decode_error.is_none());
        let response = if omitted {
            page(cut + 1, "", true)
        } else {
            full(cut + 1)
        };
        let result = fold.take(&response);
        assert!(result.decode_error.is_none(), "{id} at {cut}: {:?}", result.decode_error);
    }
    fold.take(&walk(10, "C", 1, None));
    assert!(fold.take(&page(11, "", true)).decode_error.is_some());
}

#[test]
fn a_history_declaration_names_its_streams_and_each_walks_an_absolute_path() {
    let mut profile: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../../../rows/sources/kalshi.json")).unwrap();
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
    // Kalshi names rest/positions (settlement_status=all) as its positions inventory, and its
    // fills among the streams of the account's postings.
    assert_eq!(
        original.position_inventory_stream.as_deref(),
        Some("rest/positions")
    );
    assert!(original.history_streams.iter().any(|stream| stream == "rest/fills"));
    assert_eq!(
        original.unfiltered_paths["rest/positions"],
        "/trade-api/v2/portfolio/positions?settlement_status=all"
    );
    // A declaration that does not name its history streams is refused, and so is a path that
    // is not absolute.
    let mut unnamed = profile.clone();
    unnamed["terms"][index]["rule"]
        .as_object_mut()
        .unwrap()
        .remove("history_streams");
    assert_eq!(
        load(&unnamed).unwrap_err().detail,
        "cash_history_streams missing history_streams"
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
    assert_eq!(ledger.postings.len() - ledger.posting_terms.len(), 244);
    assert!(!matches!(
        fold.view()
            .check_account_conservation("polymarket-us", "coverage-control"),
        Verdict::Established { .. }
    ));
}

#[test]
fn a_history_page_asked_again_after_an_unanswered_request_continues_its_walk() {
    // Capture asks a recorded walk's lost page again: the request is on the tape twice, the
    // first without an answer, and the walk goes on to its last page with nothing refused.
    let mut retried = fold_with_sources();
    for record in [request(2, 1, None), page(3, "next", false), request(4, 2, Some("next")), request(5, 2, Some("next"))] {
        let taken = retried.take(&record);
        assert!(taken.decode_error.is_none(), "{:?}: {:?}", record.seq, taken.decode_error);
    }
    let mut last = page(6, "", true);
    if let Record::Frame { kind, .. } = &mut last.record {
        *kind = codec::FRAME_KIND_HISTORY_COMPLETE;
    }
    let taken = retried.take(&last);
    assert!(taken.decode_error.is_none(), "the walk's last page: {:?}", taken.decode_error);
    // Its first page asked again restarts nothing it has not already restarted.
    let mut first_again = fold_with_sources();
    for record in [request(2, 1, None), request(3, 1, None), page(4, "", true)] {
        assert!(first_again.take(&record).decode_error.is_none());
    }

    // Asking again is the same page of the same walk at the same cursor, and nothing else: an
    // unanswered request followed by one for another cursor breaks the lineage, as before.
    let mut other_cursor = fold_with_sources();
    other_cursor.take(&request(2, 1, None));
    other_cursor.take(&page(3, "next", false));
    other_cursor.take(&request(4, 2, Some("next")));
    assert!(other_cursor.take(&request(5, 2, Some("other"))).decode_error.is_some());
    // And a later page of another walk while one is unanswered starts nothing.
    let mut other_walk = fold_with_sources();
    other_walk.take(&request(2, 1, None));
    other_walk.take(&page(3, "next", false));
    other_walk.take(&request(4, 2, Some("next")));
    assert!(other_walk.take(&walk(5, "another-walk", 2, Some("next"))).decode_error.is_some());
}

#[test]
fn filtered_requests_broken_cursors_and_a_missing_source_are_refused() {
    let mut eof_only = fold_with_sources();
    let mut eof = page(2, "", true);
    if let Record::Frame { kind, .. } = &mut eof.record {
        *kind = codec::FRAME_KIND_HISTORY_COMPLETE;
    }
    assert!(eof_only.take(&eof).decode_error.is_none());

    let mut broken = fold_with_sources();
    broken.take(&request(2, 1, None));
    broken.take(&page(3, "next", false));
    assert!(broken
        .take(&request(4, 2, Some("different")))
        .decode_error
        .is_some());

    let mut filtered = fold_with_sources();
    let mut filtered_request = request(2, 1, None);
    if let Record::Frame { payload, .. } = &mut filtered_request.record {
        let mut value: serde_json::Value = serde_json::from_slice(payload).expect("JSON");
        value["target"] = json!("/v1/portfolio/activities?limit=100&types=ACTIVITY_TYPE_TRADE");
        *payload = serde_json::to_vec(&value).expect("JSON");
    }
    assert!(filtered.take(&filtered_request).decode_error.is_some());

    let mut missing_source = Fold::declared().expect("checked-in declarations");
    missing_source
        .load_venue_terms_bytes(include_bytes!("../../../../rows/sources/polymarket-us.json"))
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
}

#[test]
fn pmus_2038z_open_short_fill_reconciles_exact_zero_residual_in_collateralized_cash_and_rejects_margin_tamper() {
    use exact::certificate::Verdict;
    use exact::decimal::{read as read_decimal, Exponents};

    let q = |s: &str| read_decimal(s.as_bytes(), Exponents::None).expect("decimal");
    let usd = exact::name::Asset::of(exact::name::Scoped::of(b"asset", b"USD"));

    let bal_before_fermen = br#"{"balances":[{"currentBalance":154.5534,"currency":"USD","lastUpdated":null,"buyingPower":130.9234,"assetNotional":0,"assetAvailable":0,"pendingCredit":0,"openOrders":0,"unsettledFunds":0,"pendingWithdrawals":[],"marginRequirement":23.63,"balanceReservation":0,"depositReservation":0,"bonusReservation":0,"displayedBonus":0,"displayedAvailableSoon":0,"displayedCash":130.9234,"availableToWithdraw":130.92,"bonusHold":0,"bonusPositions":null}]}"#;
    let bal_after_fermen = br#"{"balances":[{"currentBalance":154.5704,"currency":"USD","lastUpdated":null,"buyingPower":130.8904,"assetNotional":0,"assetAvailable":0,"pendingCredit":0,"openOrders":0,"unsettledFunds":0,"pendingWithdrawals":[],"marginRequirement":23.68,"balanceReservation":0,"depositReservation":0,"bonusReservation":0,"displayedBonus":0,"displayedAvailableSoon":0,"displayedCash":130.8904,"availableToWithdraw":130.89,"bonusHold":0,"bonusPositions":null}]}"#;
    let bal_tampered_margin = br#"{"balances":[{"currentBalance":154.5704,"currency":"USD","lastUpdated":null,"buyingPower":130.8903,"assetNotional":0,"assetAvailable":0,"pendingCredit":0,"openOrders":0,"unsettledFunds":0,"pendingWithdrawals":[],"marginRequirement":23.6801,"balanceReservation":0,"depositReservation":0,"bonusReservation":0,"displayedBonus":0,"displayedAvailableSoon":0,"displayedCash":130.8903,"availableToWithdraw":130.89,"bonusHold":0,"bonusPositions":null}]}"#;
    // Exact recorded 2038Z seq 22,701,299 ACTIVITY_TYPE_TRADE for EAWKDPG0H6Y0 (passive BUY_SHORT
    // 0.05 @ 0.34 YES, cost = 0.033, fee = 0.0000, transactTime = 2026-12-14T20:48:26.433737684Z).
    let act_fermen = br#"{"activities":[{"type":"ACTIVITY_TYPE_TRADE","trade":{"id":"EAWKDPG0H6Y0","aggressorExecution":{"id":"EAWKDPG0H6Y1","order":{"id":"EAWKDPG016MW","marketSlug":"astatc-nfl-passtds-ou-2027-01-10-fermen","side":"ORDER_SIDE_BUY","type":"ORDER_TYPE_LIMIT","price":{"value":"0.34","currency":"USD"},"quantity":0.05,"cumQuantity":0.05,"leavesQuantity":0,"tif":"TIME_IN_FORCE_GOOD_TILL_CANCEL","goodTillTime":null,"intent":"ORDER_INTENT_BUY_LONG","state":"ORDER_STATE_FILLED","commissionNotionalTotalCollected":{"value":"0.0000","currency":"USD"}},"lastShares":"0.0500","lastPx":{"value":"0.3400","currency":"USD"},"type":"EXECUTION_TYPE_FILL","transactTime":"2026-12-14T20:48:26.433737684Z","tradeId":"EAWKDPG0H6Y0","aggressor":true,"commissionNotionalCollected":{"value":"0.0000","currency":"USD"}},"passiveExecution":{"id":"EAWKDPG0H6Y2","order":{"id":"EAW5SWN016TE","marketSlug":"astatc-nfl-passtds-ou-2027-01-10-fermen","side":"ORDER_SIDE_SELL","type":"ORDER_TYPE_LIMIT","price":{"value":"0.34","currency":"USD"},"quantity":7,"cumQuantity":0.05,"leavesQuantity":6.95,"tif":"TIME_IN_FORCE_GOOD_TILL_CANCEL","goodTillTime":null,"intent":"ORDER_INTENT_BUY_SHORT","state":"ORDER_STATE_PARTIALLY_FILLED","commissionNotionalTotalCollected":{"value":"0.0000","currency":"USD"}},"lastShares":"0.0500","lastPx":{"value":"0.3400","currency":"USD"},"type":"EXECUTION_TYPE_PARTIAL_FILL","transactTime":"2026-12-14T20:48:26.433737684Z","tradeId":"EAWKDPG0H6Y0","aggressor":false,"commissionNotionalCollected":{"value":"0.0000","currency":"USD"}},"marketSlug":"astatc-nfl-passtds-ou-2027-01-10-fermen","state":"TRADE_STATE_NEW","createTime":"2026-12-14T20:48:26.433737684Z","updateTime":"2026-12-14T20:48:26.433737684Z","price":{"value":"0.3400","currency":"USD"},"qty":"0","cost":{"value":"0.033","currency":"USD"},"aggressor":{"id":"EAWKDPG016MW","marketSlug":"astatc-nfl-passtds-ou-2027-01-10-fermen","side":"ORDER_SIDE_BUY","intent":"ORDER_INTENT_BUY_LONG"},"passive":{"id":"EAW5SWN016TE","marketSlug":"astatc-nfl-passtds-ou-2027-01-10-fermen","side":"ORDER_SIDE_SELL","intent":"ORDER_INTENT_BUY_SHORT"},"isAggressor":false,"qtyDecimal":"0.0500"}}],"eof":true}"#;

    let run_fold = |final_balance: &[u8]| {
        let mut fold = fold_with_sources();
        let raw_env = |seq: u64, wall_ns: u64, origin: &str, channel: &str, payload: &[u8]| Envelope {
            seq: Seq(seq),
            stamp: Stamp {
                wall_ns,
                monotonic_ns: seq,
            },
            record: Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                account: "pmus-2038z".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: payload.to_vec(),
            },
        };
        let t_open: u64 = 1_797_280_744_657_711_379; // 2026-12-14T20:39:04.657Z (seq 155)
        let t_bal2: u64 = 1_797_281_320_781_845_611; // 2026-12-14T20:48:40.781Z (seq 22694408)
        let t_act: u64 = 1_797_281_325_000_000_000;  // 2026-12-14T20:48:45.000Z (seq 22701299)
        let t_bal3: u64 = 1_797_282_137_331_338_376; // 2026-12-14T21:02:17.331Z (seq 51560756)

        // Establish custody and NTP clock truth (offset=0, ±1ms).
        let word = Envelope {
            seq: Seq(1),
            stamp: Stamp {
                wall_ns: t_open - 1_000_000_000,
                monotonic_ns: 1,
            },
            record: Record::Word {
                said: "2038Z PMUS short-fill conservation control".to_owned(),
                at: "2026-12-14T20:39:03Z".to_owned(),
                given_in: "test".to_owned(),
                acting: vec!["polymarket-us".to_owned()],
                withdrawn_bound: None,
            },
        };
        assert!(fold.take(&word).decode_error.is_none());
        let mut ntp = vec![0u8; 64];
        ntp[0] = (4 << 3) | 4;
        ntp[1] = 2;
        let ntp_unix = u32::try_from((t_open - 500_000_000) / 1_000_000_000).expect("unix secs");
        ntp[40..44].copy_from_slice(&ntp_unix.wrapping_add(2_208_988_800).to_be_bytes());
        ntp[48..56].copy_from_slice(&0i64.to_le_bytes());
        ntp[56..64].copy_from_slice(&500_000u64.to_le_bytes());
        let ntp_env = Envelope {
            seq: Seq(2),
            stamp: Stamp {
                wall_ns: t_open - 500_000_000,
                monotonic_ns: 2,
            },
            record: Record::Frame {
                stream_id: 2,
                origin: "cloudflare_ntp".to_owned(),
                channel: "ntp/v4".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 4,
                payload: ntp,
            },
        };
        assert!(fold.take(&ntp_env).decode_error.is_none());

        // Opening rest/balances at seq 155: 154.5534 - 23.63 = 130.9234.
        assert!(
            fold.take(&raw_env(3, t_open, "polymarket-us", "rest/balances", bal_before_fermen))
                .decode_error
                .is_none()
        );
        // Next rest/balances at seq 22,694,408 arrives AHEAD of rest/activities: 130.8904 (pending).
        assert!(
            fold.take(&raw_env(4, t_bal2, "polymarket-us", "rest/balances", bal_after_fermen))
                .decode_error
                .is_none()
        );
        // rest/activities delivers fermen BUY_SHORT 0.05 @ 0.34, cost = 0.033 (-0.033).
        assert!(
            fold.take(&raw_env(5, t_act, "polymarket-us", "rest/activities", act_fermen))
                .decode_error
                .is_none()
        );
        // Final rest/balances confirms 130.9234 - 0.033 = 130.8904.
        assert!(
            fold.take(&raw_env(6, t_bal3, "polymarket-us", "rest/balances", final_balance))
                .decode_error
                .is_none()
        );
        fold
    };

    let ok = run_fold(bal_after_fermen);
    let ledger = ok
        .view()
        .account("polymarket-us", "pmus-2038z", &usd)
        .expect("pmus ledger");
    assert!(
        matches!(
            ok.view().check_opening_cash(ledger),
            Verdict::Established { ref checked } if *checked == q("130.8904")
        ),
        "exact 2038Z fermen short fill must reconcile to 130.8904 with zero residual"
    );
    assert!(ok.view().check_laws().is_ok());
    assert!(ok.view().never_explained().is_empty());

    // Adversarial control: a $0.0001 perturbation in marginRequirement MUST fail closed.
    let bad = run_fold(bal_tampered_margin);
    let bad_ledger = bad
        .view()
        .account("polymarket-us", "pmus-2038z", &usd)
        .expect("bad pmus ledger");
    assert!(
        !matches!(
            bad.view().check_opening_cash(bad_ledger),
            Verdict::Established { .. }
        ),
        "marginRequirement perturbation of $0.0001 must refuse cash conservation"
    );
}
