//! The original account occurrences and governing documents are held fixed while a source
//! declaration is changed, removed, and restored. A declaration is never retained in the
//! mutation base merely because the original capture also carried an older copy of it.

use std::collections::BTreeSet;
use std::path::Path;

use exact::certificate::Verdict;
use exact::num::Q;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};
use view::{Event, Stamp, View};

use super::{drop_term, load_terms, mutate_term, sources_dir};

pub(super) struct NativeFacts {
    without_declarations: View,
}

fn text<'a>(value: &'a Value, name: &str) -> &'a str {
    value[name]
        .as_str()
        .filter(|value| !value.is_empty())
        .expect("original named field")
}

fn append(fold: &mut intake::Fold, facts: &mut Vec<(u64, Stamp, Event)>, record: Envelope) {
    let result = fold.take(&record);
    assert!(
        result.decode_error.is_none(),
        "original account source: {:?}",
        result.decode_error
    );
    facts.extend(
        result
            .events
            .into_iter()
            .filter(|event| !matches!(event, Event::VenueTermDeclared(_)))
            .map(|event| (result.cut, result.stamp, event)),
    );
}

impl NativeFacts {
    pub(super) fn load() -> Self {
        let bundle = intake::provenance::load_source_bundle(&sources_dir())
            .expect("original governing sources");
        let mut publisher = View::new();
        for frame in bundle
            .frames
            .iter()
            .filter(|frame| frame.origin == intake::provenance::DOCUMENT_ORIGIN)
        {
            let document = view::RetainedSourceDocument::from_bytes(
                exact::name::Source::of(exact::name::Scoped::of(
                    frame.origin.as_bytes(),
                    frame.channel.as_bytes(),
                )),
                frame.payload.clone(),
            );
            publisher.apply(
                0,
                Stamp {
                    wall_ns: 0,
                    monotonic_ns: 0,
                },
                &document.into_event(),
            );
        }
        publisher.prepare_source_texts().expect("original PDF text");
        let mut fold = intake::Fold::new();
        fold.load_default_venue_terms()
            .expect("original source terms");
        let mut facts = Vec::new();
        let original = evidence::read("native-account-sources/envelopes.bin");
        let mut remaining = original.as_slice();
        let mut previous = None;
        let mut last = 0;
        while !remaining.is_empty() {
            let length = u32::from_le_bytes(
                remaining
                    .get(..4)
                    .expect("original record length")
                    .try_into()
                    .expect("four-byte native length"),
            );
            let length = usize::try_from(length).expect("native envelope fits memory");
            let end = 4usize.checked_add(length).expect("original framing length");
            let record =
                tape::record::decode_body(remaining.get(4..end).expect("whole original envelope"))
                    .expect("original native tape framing");
            assert!(
                previous.is_none_or(|cut| cut < record.seq.0),
                "original occurrence order"
            );
            last = record.seq.0;
            previous = Some(last);
            append(&mut fold, &mut facts, record);
            remaining = &remaining[end..];
        }
        // The retained original producer grammar remains its own fact. The current source
        // declarations are acquired separately and do not rewrite that grammar or its cut.
        for frame in bundle
            .frames
            .into_iter()
            .filter(|frame| frame.origin != intake::provenance::DOCUMENT_ORIGIN)
        {
            last += 1;
            append(
                &mut fold,
                &mut facts,
                Envelope {
                    seq: Seq(last),
                    stamp: tape::clock::now(),
                    record: Record::Frame {
                        stream_id: 0,
                        origin: frame.origin,
                        channel: frame.channel,
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: frame.payload,
                    },
                },
            );
        }
        let selections: Value = serde_json::from_slice(&evidence::read(
            "native-account-sources/public_selection.json",
        ))
        .expect("retained public capture selection");
        for selection in selections.as_array().expect("selection inventory") {
            let manifest_name = text(selection, "manifest");
            let bytes = evidence::read(manifest_name);
            let manifest: Value = serde_json::from_slice(&bytes).expect("original manifest");
            let indices: Vec<_> = selection["indices"]
                .as_array()
                .expect("original entry indices")
                .iter()
                .map(|index| {
                    usize::try_from(index.as_u64().expect("native index")).expect("index fits")
                })
                .collect();
            let parent = Path::new(manifest_name)
                .parent()
                .expect("manifest directory");
            for index in &indices {
                let path = parent.join(text(&manifest["entries"][*index], "file"));
                evidence::read(path.to_str().expect("retained path"));
            }
            // These original receipts name settled events. The producer now gives each
            // status a distinct decoder channel; the native request and response stay intact.
            let channel = if selection["origin"] == "kalshi"
                && selection["path"] == "/trade-api/v2/events"
                && selection["channel"] == "rest/events"
            {
                for index in &indices {
                    let query = &manifest["entries"][*index]["params"];
                    assert_eq!(query["status"], "settled");
                    assert_eq!(query["with_nested_markets"], "true");
                }
                "rest/events_settled"
            } else {
                text(selection, "channel")
            };
            let records = intake::archive::load_capture_entries(
                &evidence::root().join(manifest_name),
                text(selection, "origin"),
                "",
                &[(text(selection, "path").to_owned(), channel.to_owned())],
                Some(&indices),
            )
            .expect("original public pages and receipts");
            assert_eq!(records.len(), indices.len());
            for record in records {
                last += 1;
                append(
                    &mut fold,
                    &mut facts,
                    Envelope {
                        seq: Seq(last),
                        stamp: tape::clock::now(),
                        record,
                    },
                );
            }
        }
        let receipts: Value = serde_json::from_slice(&evidence::read(
            "native-account-sources/issuer_selection.json",
        ))
        .expect("original issuer receipt selection");
        for receipt in receipts.as_array().expect("issuer receipt inventory") {
            last += 1;
            append(
                &mut fold,
                &mut facts,
                Envelope {
                    seq: Seq(last),
                    stamp: tape::clock::now(),
                    record: Record::Frame {
                        stream_id: 0,
                        origin: text(receipt, "origin").to_owned(),
                        channel: "issuer/gmail".to_owned(),
                        account: text(receipt, "account").to_owned(),
                        direction: Direction::In,
                        kind: 200,
                        payload: evidence::read(text(receipt, "path")),
                    },
                },
            );
        }
        let manifest = "20261205T073848Z/manifest.json";
        evidence::read(manifest);
        let records = intake::archive::load_capture_manifest(
            &evidence::root().join(manifest),
            "polymarket-us",
            "original-posting-control",
            &[
                (
                    "/v1/account/balances".to_owned(),
                    "rest/balances".to_owned(),
                ),
                (
                    "/v1/portfolio/positions".to_owned(),
                    "rest/positions".to_owned(),
                ),
                (
                    "/v1/portfolio/activities".to_owned(),
                    "rest/activities".to_owned(),
                ),
            ],
        )
        .expect("complete original PMUS capture");
        assert_eq!(records.len(), 73);
        for record in records {
            last += 1;
            append(
                &mut fold,
                &mut facts,
                Envelope {
                    seq: Seq(last),
                    stamp: tape::clock::now(),
                    record,
                },
            );
        }
        for (cut, stamp, event) in facts {
            publisher.apply(cut, stamp, &event);
        }
        Self {
            without_declarations: publisher,
        }
    }

    pub(super) fn view(&self, changed_origin: &str, changed: &[u8]) -> View {
        let mut result = self.without_declarations.clone();
        for (origin, name) in [
            ("polymarket-us", "polymarket-us"),
            ("kalshi", "kalshi"),
            ("coinbase", "coinbase"),
            ("ibkr", "ibkr"),
        ] {
            let bytes = if origin == changed_origin {
                changed.to_vec()
            } else {
                std::fs::read(sources_dir().join(format!("{name}.json")))
                    .expect("original declaration set")
            };
            load_terms(&mut result, &bytes);
        }
        result
    }
}

fn admitted(verdict: Verdict<Q>) -> bool {
    matches!(verdict, Verdict::Established { .. })
}

fn plus_one(raw: &[u8], id: &str) -> Vec<u8> {
    mutate_term(raw, id, |term| {
        let original = term["rule"]["expression"].clone();
        term["rule"]["expression"] = json!({"add":[original,{"const":"1"}]});
    })
}

fn posting_count(view: &View, origin: &str, kind: &str) -> (usize, usize) {
    let mut present = 0;
    let mut established = 0;
    for ledger in view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == origin)
    {
        for input in ledger
            .posting_inputs
            .values()
            .filter(|input| input.kind == kind)
        {
            let amount = &ledger.postings[&input.posting_id].amount;
            present += 1;
            established += usize::from(admitted(view.check_recorded_posting(
                ledger,
                &input.posting_id,
                amount,
            )));
            if admitted(view.check_recorded_posting(ledger, &input.posting_id, amount)) {
                assert!(
                    !admitted(view.check_recorded_posting(
                        ledger,
                        &input.posting_id,
                        &amount.add(&Q::one())
                    )),
                    "a changed native amount must not supply its own cause"
                );
            }
        }
    }
    (present, established)
}

#[derive(Clone, Copy)]
enum NativeConsumer {
    PositionSettlement,
    PositionStatement,
    IssuerOrderFees,
    QuoteOrder,
    AcquiredOrderAsset,
    InclusiveRetailQuote,
}

fn consumer_checks(view: &View, origin: &str, consumer: NativeConsumer) -> Vec<bool> {
    let mut checks = Vec::new();
    if let NativeConsumer::PositionSettlement = consumer {
        for (_, ledger) in view
            .all_account_positions()
            .iter()
            .filter(|((venue, _), _)| venue == origin)
        {
            for input in ledger
                .posting_inputs
                .values()
                .filter(|input| input.kind == "settlement_position")
            {
                let position = &ledger.positions[&view::scoped_key(input.listing.id())];
                let amount = &position.postings[&input.posting_id];
                let check = admitted(view.check_recorded_position(
                    origin,
                    ledger,
                    &input.listing,
                    &input.posting_id,
                    amount,
                ));
                if check {
                    assert!(!admitted(view.check_recorded_position(
                        origin,
                        ledger,
                        &input.listing,
                        &input.posting_id,
                        &amount.add(&Q::one())
                    )));
                }
                checks.push(check);
            }
        }
        return checks;
    }
    for ledger in view
        .accounts()
        .values()
        .filter(|ledger| ledger.origin == origin)
    {
        match consumer {
            NativeConsumer::PositionStatement => {
                for statement in ledger.market_position_statements.values() {
                    checks.push(admitted(
                        view.check_market_position_statement(ledger, statement),
                    ));
                }
            }
            NativeConsumer::IssuerOrderFees => {
                for id in ledger.fee_posting_inputs.keys() {
                    let amount = &ledger.postings[id].amount;
                    let check = match view.check_recorded_fee_assessment(ledger, id, amount) {
                        Ok(assessment) => {
                            matches!(
                                assessment.basis,
                                view::FeeAssessmentBasis::IssuerStatement { .. }
                            ) && admitted(assessment.verdict)
                        }
                        Err(_) => false,
                    };
                    if check {
                        if let Ok(assessment) =
                            view.check_recorded_fee_assessment(ledger, id, &amount.add(&Q::one()))
                        {
                            assert!(!admitted(assessment.verdict));
                        }
                    }
                    checks.push(check);
                }
            }
            NativeConsumer::QuoteOrder | NativeConsumer::AcquiredOrderAsset => {
                for leg in ledger.order_cash_legs.values() {
                    if matches!(consumer, NativeConsumer::AcquiredOrderAsset)
                        && leg.kind != view::OrderCashLegKind::AcquiredAsset
                    {
                        continue;
                    }
                    let amount = &ledger.postings[&leg.posting_id].amount;
                    let check = admitted(view.check_order_cash(ledger, &leg.posting_id, amount));
                    if check {
                        assert!(!admitted(view.check_order_cash(
                            ledger,
                            &leg.posting_id,
                            &amount.add(&Q::one())
                        )));
                    }
                    checks.push(check);
                }
            }
            NativeConsumer::InclusiveRetailQuote => {
                for posting in ledger.wallet_trade_postings.values() {
                    let Some(trade) = view.quoted_trade_for_posting(ledger, posting) else {
                        continue;
                    };
                    if ledger.asset != trade.cash.asset
                        || !ledger
                            .posting_inputs
                            .get(&posting.posting_id)
                            .is_some_and(|input| {
                                matches!(
                                    input.kind.as_str(),
                                    "retail_quote_inclusive" | "completed_exchange_assessment"
                                )
                            })
                    {
                        continue;
                    }
                    let amount = &ledger.postings[&posting.posting_id].amount;
                    let check =
                        admitted(view.check_recorded_posting(ledger, &posting.posting_id, amount));
                    if check {
                        assert!(!admitted(view.check_recorded_posting(
                            ledger,
                            &posting.posting_id,
                            &amount.add(&Q::one())
                        )));
                    }
                    checks.push(check);
                }
            }
            NativeConsumer::PositionSettlement => {
                unreachable!("position consumer handled separately")
            }
        }
    }
    checks
}

fn basis_quantities(view: &View) -> Vec<Option<Q>> {
    let mut quantities = Vec::new();
    for ((origin, account), ledger) in view
        .all_account_positions()
        .iter()
        .filter(|((origin, _), _)| origin == "polymarket-us")
    {
        for position in ledger.positions.values() {
            if !ledger.posting_inputs.values().any(|input| {
                input.kind == "execution_position" && input.listing == position.listing
            }) {
                continue;
            }
            quantities.push(
                view.position_basis(origin, account, &position.listing, "position_basis")
                    .map(|basis| basis.quantity),
            );
        }
    }
    quantities
}

pub fn verify(pmus_raw: &[u8], kalshi_raw: &[u8], coinbase_raw: &[u8]) -> BTreeSet<String> {
    let facts = NativeFacts::load();
    let mut tested = BTreeSet::new();
    for (origin, raw, ids) in [
        (
            "polymarket-us",
            pmus_raw,
            vec!["pmus.settlement_cash", "pmus.cash_transfer"],
        ),
        (
            "kalshi",
            kalshi_raw,
            vec![
                "kalshi.execution_principal",
                "kalshi.cash_transfer",
                "kalshi.settlement_cash",
                "kalshi.paired_collateral_step",
                "kalshi.transfer_fee_assessment",
            ],
        ),
        (
            "coinbase",
            coinbase_raw,
            vec![
                "coinbase.retail_quote",
                "coinbase.retail_quantity",
                "coinbase.external_transfer",
                "coinbase.completed_exchange_assessment",
                "coinbase.custody_transfer_assessment",
                "coinbase.custody_conversion_assessment",
            ],
        ),
    ] {
        let baseline = facts.view(origin, raw);
        for id in ids {
            let record = baseline
                .venue_terms()
                .get(&(origin.to_owned(), id.to_owned()))
                .expect("source declaration");
            let view::VenueTermRule::PostingFormula(formula) = &record.rule else {
                panic!("posting declaration");
            };
            let kind = &formula.posting_kind;
            let (present, established) = posting_count(&baseline, origin, kind);
            assert!(present > 0, "{id} requires original native occurrences");
            assert_eq!(
                present, established,
                "{id} original source and native amounts"
            );
            let changed = facts.view(origin, &plus_one(raw, id));
            assert_eq!(
                posting_count(&changed, origin, kind),
                (present, 0),
                "{id} changed law must reject original money"
            );
            drop(changed);
            let missing = facts.view(origin, &drop_term(raw, id));
            assert_eq!(
                posting_count(&missing, origin, kind),
                (present, 0),
                "{id} requires its actual applicable law"
            );
            drop(missing);
            let restored = facts.view(origin, raw);
            assert_eq!(
                posting_count(&restored, origin, kind),
                (present, established),
                "{id} exact restoration"
            );
            assert!(tested.insert(id.to_owned()));
        }
    }
    for (origin, raw, id, consumer) in [
        (
            "kalshi",
            kalshi_raw,
            "kalshi.settlement_position",
            NativeConsumer::PositionSettlement,
        ),
        (
            "kalshi",
            kalshi_raw,
            "kalshi.paired_collateral",
            NativeConsumer::PositionStatement,
        ),
        (
            "kalshi",
            kalshi_raw,
            "kalshi.closed_position_cash_report",
            NativeConsumer::PositionStatement,
        ),
        (
            "kalshi",
            kalshi_raw,
            "kalshi.order_fee_assessment",
            NativeConsumer::IssuerOrderFees,
        ),
        (
            "coinbase",
            coinbase_raw,
            "coinbase.completed_quote_order_cash",
            NativeConsumer::QuoteOrder,
        ),
        (
            "coinbase",
            coinbase_raw,
            "coinbase.completed_quote_order_components",
            NativeConsumer::QuoteOrder,
        ),
        (
            "coinbase",
            coinbase_raw,
            "coinbase.completed_order_asset",
            NativeConsumer::AcquiredOrderAsset,
        ),
        (
            "coinbase",
            coinbase_raw,
            "coinbase.retail_quote_inclusive",
            NativeConsumer::InclusiveRetailQuote,
        ),
    ] {
        let baseline = facts.view(origin, raw);
        let original = consumer_checks(&baseline, origin, consumer);
        assert!(
            !original.is_empty() && original.iter().all(|check| *check),
            "{id} original native consumer"
        );
        drop(baseline);
        let changed = facts.view(origin, &plus_one(raw, id));
        let changed_checks = consumer_checks(&changed, origin, consumer);
        assert_eq!(changed_checks.len(), original.len());
        assert!(
            changed_checks.iter().all(|check| !check),
            "{id} must reject changed source law"
        );
        drop(changed);
        let missing = facts.view(origin, &drop_term(raw, id));
        let missing_checks = consumer_checks(&missing, origin, consumer);
        assert_eq!(missing_checks.len(), original.len());
        assert!(
            missing_checks.iter().all(|check| !check),
            "{id} must reject missing source law"
        );
        drop(missing);
        let restored = facts.view(origin, raw);
        assert_eq!(
            consumer_checks(&restored, origin, consumer),
            original,
            "{id} exact restoration"
        );
        assert!(tested.insert(id.to_owned()));
    }
    let id = "pmus.position_basis";
    let baseline = facts.view("polymarket-us", pmus_raw);
    let original = basis_quantities(&baseline);
    assert!(
        !original.is_empty() && original.iter().all(Option::is_some),
        "complete native intent bases"
    );
    drop(baseline);
    let changed = facts.view("polymarket-us", &plus_one(pmus_raw, id));
    let changed_quantities = basis_quantities(&changed);
    assert_eq!(changed_quantities.len(), original.len());
    assert!(
        changed_quantities
            .iter()
            .zip(&original)
            .all(|(changed, original)| changed != original)
    );
    drop(changed);
    let missing = facts.view("polymarket-us", &drop_term(pmus_raw, id));
    assert!(basis_quantities(&missing).iter().all(Option::is_none));
    drop(missing);
    assert!(basis_quantities(&facts.view("polymarket-us", pmus_raw)) == original);
    assert!(tested.insert(id.to_owned()));

    for id in [
        "kalshi.taker_fee_quadratic_20260310",
        "kalshi.order_fee_fold_20260310",
        "kalshi.balance_precision_20260205",
    ] {
        let baseline = facts.view("kalshi", kalshi_raw);
        let mut original = Vec::new();
        for ledger in baseline
            .accounts()
            .values()
            .filter(|ledger| ledger.origin == "kalshi")
        {
            for (key, input) in &ledger.fee_posting_inputs {
                let selected = match baseline.resolve_fee_terms(ledger, input) {
                    Ok(terms) => terms.term_ids_used.iter().any(|term| term == id),
                    Err(_) => false,
                };
                let checked = match baseline.check_recorded_fee(ledger, key) {
                    Ok(verdict) => admitted(verdict),
                    Err(_) => false,
                };
                if selected && checked {
                    original.push((ledger.account.clone(), ledger.asset.clone(), key.clone()));
                }
            }
        }
        assert!(
            !original.is_empty(),
            "{id} needs recorded native fee occurrences in its own effective interval"
        );
        let checks = |view: &View| {
            original
                .iter()
                .map(|(account, asset, id)| {
                    let ledger = view
                        .account("kalshi", account, asset)
                        .expect("original keeper ledger");
                    match view.check_recorded_fee(ledger, id) {
                        Ok(verdict) => admitted(verdict),
                        Err(_) => false,
                    }
                })
                .collect::<Vec<_>>()
        };
        let altered = mutate_term(kalshi_raw, id, |term| {
            match term["rule"]["kind"].as_str().expect("declared fee rule") {
                "fee_formula" => term["rule"]["rate"]["factor"] = json!("0.11"),
                "order_fee_fold" => {
                    term["rule"] = json!({"kind":"order_fee_fold","mode":"per_fill"})
                }
                "balance_precision" => term["rule"]["quantum"] = json!("1"),
                _ => panic!("the selected dated declaration is not a fee rule"),
            }
        });
        let changed = facts.view("kalshi", &altered);
        assert!(
            checks(&changed).iter().any(|check| !check),
            "{id} must change an actual native fee calculation"
        );
        drop(changed);
        let missing = facts.view("kalshi", &drop_term(kalshi_raw, id));
        assert!(
            checks(&missing).iter().all(|check| !check),
            "{id} has no historical current-snapshot fallback"
        );
        drop(missing);
        assert!(
            checks(&facts.view("kalshi", kalshi_raw))
                .iter()
                .all(|check| *check)
        );
        assert!(tested.insert(id.to_owned()));
    }
    tested
}
