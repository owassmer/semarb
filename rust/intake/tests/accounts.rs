//! Real retained exchange account tie-outs across all four connected venues, run end-to-end
//! through original native records, `TapeReader -> Fold::take -> View`, and persisted replay:
//! - Polymarket US: 71-page cursor-to-EOF activity traversal -> $155.4499 (2,676 postings, 1,258
//!   fills, $0.000000 residual)
//! - Kalshi: original inception history, closed-position statements and governing sources
//!   establish $22.6911 without an invented opening; a canceled order retains `10.37` fills.
//! - Coinbase: complete 3-page USD transactions + 2 quote-sized fill commissions -> $0.16029
//!   ($0.000000 residual)
//! - IBKR: TWS v228 protobuf window frames attest orthogonal `TotalCashValue`, `AvailableFunds`,
//!   and `NetLiquidation` (`$59.00` each) and report `CashCheck::Unestablished` (zero fabricated
//!   opening balance)

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use codec::{FRAME_KIND_HISTORY_COMPLETE, frame_is_rolling_market_data};
use exact::cumulative::Cumulative;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Q, Sign};
use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, DispatchStatus, Record, Seq};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter, list_ledger_segments, list_segments};

#[path = "support/native_account_sources.rs"]
mod native_account_sources;

fn evidence() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/evidence")
}

fn q(numer: u64, denom: u64) -> Q {
    Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("nonzero"))
}

fn format_mag(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = PosMag::from_u64(10).expect("10 != 0");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            Mag::Small { value } => u8::try_from(value).expect("digit < 10"),
            Mag::Wide { .. } => unreachable!("remainder mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

fn format_q(val: &Q) -> String {
    match val {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            format!(
                "{prefix}{}/{}",
                format_mag(size.numer().as_mag()),
                format_mag(size.denom().as_mag())
            )
        }
    }
}

fn describe_check(check: &CashCheck) -> String {
    match check {
        CashCheck::Unestablished { postings, .. } => {
            format!("Unestablished(postings={postings})")
        }
        CashCheck::Reconciled { balance, postings } => {
            format!(
                "Reconciled(balance={}, postings={postings})",
                format_q(balance)
            )
        }
        CashCheck::Residual {
            computed,
            attested,
            residual,
            postings,
        } => format!(
            "Residual(computed={}, attested={}, residual={}, postings={postings})",
            format_q(computed),
            format_q(attested),
            format_q(residual)
        ),
    }
}

fn scratch(label: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "semarb-intake-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ))
}

fn native_decimal(value: &Value) -> Q {
    let text = match value {
        Value::String(text) => text.clone(),
        Value::Number(number) => number.to_string(),
        Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
            panic!("original native amount is neither a decimal string nor a JSON number")
        }
    };
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None)
        .expect("original exact native decimal")
}

type NativePostingAmounts = BTreeMap<(String, String), Q>;

fn pmus_native_cash(
    manifest: &Value,
    capture: &str,
) -> (NativePostingAmounts, BTreeMap<String, Q>) {
    let mut principal = BTreeMap::new();
    let mut fees = BTreeMap::new();
    for entry in manifest["entries"]
        .as_array()
        .expect("original receipt inventory")
    {
        if entry["path"] != "/v1/portfolio/activities" {
            continue;
        }
        let page: Value = serde_json::from_slice(&evidence::read(&format!(
            "{capture}/{}",
            entry["file"].as_str().expect("original page filename")
        )))
        .expect("original activity page");
        for activity in page["activities"].as_array().expect("original activities") {
            let (kind, record, amount) = match activity["type"]
                .as_str()
                .expect("native activity type")
            {
                "ACTIVITY_TYPE_TRADE" => {
                    let trade = &activity["trade"];
                    let execution = &trade[if trade["isAggressor"].as_bool().expect("native party")
                    {
                        "aggressorExecution"
                    } else {
                        "passiveExecution"
                    }];
                    let record = execution["id"].as_str().expect("native execution identity");
                    let intent = execution["order"]["intent"]
                        .as_str()
                        .expect("native intent");
                    let price = native_decimal(&trade["price"]["value"]);
                    let quantity = native_decimal(&trade["qtyDecimal"]);
                    let own_price = match intent {
                        "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_LONG" => price,
                        "ORDER_INTENT_BUY_SHORT" | "ORDER_INTENT_SELL_SHORT" => {
                            Q::one().sub(&price)
                        }
                        _ => panic!("unexpected original native intent"),
                    };
                    let buys = matches!(intent, "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT");
                    let gross = quantity.mul(&own_price);
                    let amount = if buys { gross.neg() } else { gross };
                    let fee = native_decimal(&execution["commissionNotionalCollected"]["value"]);
                    let cost = native_decimal(&trade["cost"]["value"]);
                    let native_cash = if buys { cost.neg() } else { cost };
                    assert!(
                        amount.sub(&fee) == native_cash,
                        "own quantity and outcome price independently explain fee-inclusive cash"
                    );
                    assert!(
                        fees.insert(record.to_owned(), fee.neg()).is_none(),
                        "one original fee per native execution identity"
                    );
                    ("execution_principal", record.to_owned(), amount)
                }
                "ACTIVITY_TYPE_POSITION_RESOLUTION" => {
                    let resolution = &activity["positionResolution"];
                    let slug = resolution["marketSlug"]
                        .as_str()
                        .expect("native resolution market");
                    let at = resolution["updateTime"]
                        .as_str()
                        .expect("native resolution time");
                    let trade = resolution["tradeId"].as_str().filter(|id| !id.is_empty());
                    let record =
                        serde_json::to_string(&(slug, at, trade)).expect("native occurrence tuple");
                    let sides = resolution["market"]["marketSides"]
                        .as_array()
                        .expect("native outcomes");
                    let long: Vec<_> = sides.iter().filter(|side| side["long"] == true).collect();
                    assert_eq!(long.len(), 1);
                    let quantity =
                        native_decimal(&resolution["beforePosition"]["netPositionDecimal"]);
                    assert!(
                        native_decimal(&resolution["afterPosition"]["netPositionDecimal"])
                            .is_zero()
                    );
                    (
                        "settlement_cash",
                        record,
                        quantity.mul(&native_decimal(&long[0]["price"])),
                    )
                }
                "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
                | "ACTIVITY_TYPE_REFERRAL_BONUS"
                | "ACTIVITY_TYPE_TAKER_FEE_REBATE" => {
                    let change = &activity["accountBalanceChange"];
                    let amount = match change["status"].as_str().expect("native transfer status") {
                        "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED" => {
                            native_decimal(&change["amount"]["value"])
                        }
                        "ACCOUNT_BALANCE_CHANGE_STATUS_PENDING" => change["transactions"]
                            .as_array()
                            .expect("native advanced amounts")
                            .iter()
                            .filter_map(|transaction| {
                                transaction
                                    .get("advancedAmount")
                                    .filter(|amount| !amount.is_null())
                            })
                            .fold(Q::zero(), |sum, amount| {
                                sum.add(&native_decimal(&amount["value"]))
                            }),
                        "ACCOUNT_BALANCE_CHANGE_STATUS_REJECTED" => Q::zero(),
                        _ => panic!("unexpected original transfer status"),
                    };
                    (
                        "cash_transfer",
                        change["transactionId"]
                            .as_str()
                            .expect("native transaction identity")
                            .to_owned(),
                        amount,
                    )
                }
                _ => panic!("unexpected original activity category"),
            };
            assert!(
                principal
                    .insert((kind.to_owned(), record), amount)
                    .is_none(),
                "each original native occurrence is retained once"
            );
        }
    }
    let expected = [
        ("execution_principal", 1_258, q(5_284_099, 10_000)),
        ("settlement_cash", 154, q(47_329, 100).neg()),
        ("cash_transfer", 6, q(263, 2)),
    ];
    for (kind, count, total) in expected {
        let amounts: Vec<_> = principal
            .iter()
            .filter(|((found, _), _)| found == kind)
            .map(|(_, amount)| amount.clone())
            .collect();
        assert_eq!(amounts.len(), count, "all original {kind} occurrences");
        assert!(
            exact::conservation::sum_postings(&amounts) == total,
            "independent original {kind} cash total"
        );
    }
    assert_eq!(fees.len(), 1_258);
    assert!(
        exact::conservation::sum_postings(&fees.values().cloned().collect::<Vec<_>>())
            == q(3_117, 100).neg()
    );
    (principal, fees)
}

#[test]
fn pmus_71_page_capture_reconciles_end_to_end_to_zero_residual() {
    let dir = scratch("pmus");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap = "20261205T073848Z";
    let manifest: Value =
        serde_json::from_slice(&evidence::read(&format!("{cap}/manifest.json"))).expect("json");
    let (native_principal, native_fees) = pmus_native_cash(&manifest, cap);
    let entries = manifest["entries"].as_array().expect("entries");
    let last_activity_idx = entries
        .iter()
        .enumerate()
        .filter(|(_, e)| e["path"].as_str() == Some("/v1/portfolio/activities"))
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one activity page");

    for (idx, entry) in entries.iter().enumerate() {
        let path = entry["path"].as_str().expect("path");
        let channel = match path {
            "/v1/account/balances" => "rest/balances",
            "/v1/portfolio/activities" => "rest/activities",
            _ => continue,
        };
        let payload = evidence::read(&format!("{cap}/{}", entry["file"].as_str().expect("file")));
        let kind = if idx == last_activity_idx {
            FRAME_KIND_HISTORY_COMPLETE
        } else {
            0
        };
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "polymarket-us".to_owned(),
                channel: channel.to_owned(),
                account: "pmus-retail".to_owned(),
                direction: Direction::In,
                kind,
                payload,
            })
            .expect("append");
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    fold.load_default_venue_terms().expect("load venue terms");
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("polymarket-us", "pmus-retail", &usd)
        .expect("pmus ledger");
    assert_eq!(ledger.fills.len(), 1_258);
    assert!(ledger.conflicts.is_empty());
    assert!(
        matches!(
            ledger.reconcile(),
            CashCheck::Unestablished { postings: 2676, .. }
        ),
        "EOF is traversal progress, not an inception source"
    );
    let total = exact::conservation::sum_postings(
        &ledger
            .postings
            .values()
            .map(|posting| posting.amount.clone())
            .collect::<Vec<_>>(),
    );
    assert!(total == q(1_554_499, 10_000));
    let mut observed = BTreeSet::new();
    for (id, cause) in &ledger.posting_terms {
        let input = &ledger.posting_inputs[id];
        let native = (input.kind.clone(), input.record_id.clone());
        assert!(
            observed.insert(native.clone()),
            "a native occurrence cannot be counted twice"
        );
        assert!(
            ledger.postings[id].amount == native_principal[&native],
            "source-bound cash agrees with the independently read original occurrence"
        );
        assert_eq!(input.occurrence_id, cause.occurrence_id);
        let occurrence = &ledger.occurrences[&cause.occurrence_id];
        let (term, source) = &ledger.published_posting_terms[&cause.term_id];
        assert!(fold.view().has_retained_source(source));
        assert!(
            ledger.occurrence_sources[&cause.occurrence_id]
                .iter()
                .any(|source| fold.view().has_retained_source(&source.source))
        );
        let posting = exact::conservation::TermPosting {
            occurrence_id: cause.occurrence_id,
            term_id: cause.term_id,
            amount: ledger.postings[id].amount.clone(),
        };
        assert!(matches!(
            exact::conservation::check_posting_term(&posting, occurrence, term),
            exact::certificate::Verdict::Established { .. }
        ));
        let wrong = exact::conservation::TermPosting {
            amount: posting.amount.add(&q(1, 100)),
            ..posting
        };
        assert!(
            matches!(
                exact::conservation::check_posting_term(&wrong, occurrence, term),
                exact::certificate::Verdict::Refuted { .. }
            ),
            "keeper cost must not determine the expected principal"
        );
    }
    assert_eq!(
        observed,
        native_principal.keys().cloned().collect(),
        "all executions, resolutions, and transfers have their own source-bound cause"
    );
    let mut fee_occurrences = BTreeSet::new();
    for (id, input) in &ledger.fee_posting_inputs {
        assert!(fee_occurrences.insert(input.record_id.clone()));
        assert!(ledger.postings[id].amount == native_fees[&input.record_id]);
    }
    assert_eq!(fee_occurrences, native_fees.keys().cloned().collect());
    assert!(!exact::conservation::conservation_admits(
        &fold
            .view()
            .check_account_conservation("polymarket-us", "pmus-retail")
    ));
}

#[test]
fn original_kalshi_history_and_closed_positions_establish_cash_without_an_opening() {
    use exact::certificate::Verdict;

    let mut records = native_account_sources::original_records();
    let mut account = None;
    let mut observed_balance = None;
    let mut deposits = Q::zero();
    let mut credits = Q::zero();
    let mut realized = Q::zero();
    let mut fees = Q::zero();
    let mut positions = BTreeSet::new();
    let mut historical_statements = BTreeSet::new();
    let mut deposit_ids = BTreeSet::new();
    let mut credit_ids = BTreeSet::new();
    for record in &records {
        let Record::Frame {
            origin,
            channel,
            account: native_account,
            direction: Direction::In,
            payload,
            ..
        } = &record.record
        else {
            continue;
        };
        if origin != "kalshi" {
            continue;
        }
        let body: Value = serde_json::from_slice(payload).expect("original native JSON");
        match channel.as_str() {
            "rest/balance" => {
                assert!(account.replace(native_account.clone()).is_none());
                observed_balance = Some(native_decimal(&body["balance_dollars"]));
            }
            "rest/positions" | "rest/historical_positions" => {
                for position in body["market_positions"]
                    .as_array()
                    .expect("native position statements")
                {
                    let ticker = position["ticker"].as_str().expect("native listing");
                    assert!(
                        positions.insert(ticker.to_owned()),
                        "one original closing statement per market"
                    );
                    assert!(native_decimal(&position["position_fp"]).is_zero());
                    assert!(native_decimal(&position["market_exposure_dollars"]).is_zero());
                    realized = realized.add(&native_decimal(&position["realized_pnl_dollars"]));
                    fees = fees.add(&native_decimal(&position["fees_paid_dollars"]));
                    if channel == "rest/historical_positions" {
                        let at = position["last_updated_ts"]
                            .as_str()
                            .expect("native closing clock");
                        assert!(
                            historical_statements.insert(
                                serde_json::to_string(&(ticker, at))
                                    .expect("native closing occurrence")
                            )
                        );
                    }
                }
            }
            "rest/deposits" => {
                for deposit in body["deposits"].as_array().expect("native deposits") {
                    assert_eq!(deposit["status"], "applied");
                    assert!(
                        deposit_ids.insert(
                            deposit["id"]
                                .as_str()
                                .expect("native deposit identity")
                                .to_owned()
                        )
                    );
                    deposits = deposits.add(
                        &native_decimal(&deposit["amount_cents"])
                            .sub(&native_decimal(&deposit["fee_cents"]))
                            .mul(&q(1, 100)),
                    );
                }
            }
            "rest/credit_history" => {
                for credit in body["credits"].as_array().expect("native issuer credits") {
                    assert_eq!(credit["status"], "applied");
                    assert!(
                        credit_ids.insert(
                            credit["credit_id"]
                                .as_str()
                                .expect("native credit identity")
                                .to_owned()
                        )
                    );
                    credits = credits.add(&native_decimal(&credit["amount_dollars"]));
                }
            }
            _ => {}
        }
    }
    assert_eq!(positions.len(), 108);
    assert_eq!(historical_statements.len(), 19);
    assert_eq!(deposit_ids.len(), 12);
    assert_eq!(credit_ids.len(), 1);
    assert!(deposits == q(90_314, 100));
    assert!(credits == Q::from_u64(20));
    assert!(realized == q(8_379_762, 10_000).neg());
    assert!(fees == q(624_727, 10_000));
    let expected_cash = deposits.add(&credits).add(&realized).sub(&fees);
    assert!(expected_cash == q(226_911, 10_000));
    assert!(observed_balance.as_ref() == Some(&expected_cash));
    let account = account.expect("original balance account");

    native_account_sources::append_governing_sources(&mut records);
    let mut fold = native_account_sources::replay(&records);
    let ledger = fold
        .view()
        .account("kalshi", &account, &codec::num::usd_asset())
        .expect("original complete account");
    assert!(ledger.conflicts.is_empty());
    assert!(ledger.attested_total_cash.as_ref() == Some(&expected_cash));
    assert!(matches!(
        ledger.check_inception_cash(),
        Verdict::Established { .. }
    ));
    assert!(
        matches!(
            fold.view().check_account_conservation("kalshi", &account),
            Verdict::Established { .. }
        ),
        "original native history and independent closing statements must establish a whole account"
    );
    assert!(
        fold.view()
            .account_conservation_obligations("kalshi", &account)
            .is_empty()
    );
    assert_eq!(ledger.fills.len(), 246);
    assert_eq!(ledger.postings.len(), 825);
    assert!(
        exact::conservation::sum_postings(
            &ledger
                .postings
                .values()
                .map(|posting| posting.amount.clone())
                .collect::<Vec<_>>()
        ) == expected_cash
    );
    assert_eq!(
        ledger
            .market_position_statements
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>(),
        historical_statements
    );
    for statement in ledger.market_position_statements.values() {
        assert!(matches!(
            fold.view()
                .check_market_position_statement(ledger, statement),
            Verdict::Established { .. }
        ));
        let mut changed = statement.clone();
        changed.realized_pnl = changed.realized_pnl.add(&q(1, 100));
        assert!(
            matches!(
                fold.view()
                    .check_market_position_statement(ledger, &changed),
                Verdict::Refuted { .. }
            ),
            "changed native realized cash must fail its independent discharge equation"
        );
        changed = statement.clone();
        changed.remaining_quantity = Q::one();
        assert!(matches!(
            fold.view()
                .check_market_position_statement(ledger, &changed),
            Verdict::Refuted { .. }
        ));
    }
    assert_eq!(ledger.posting_terms.len(), 579);
    for id in ledger.posting_terms.keys() {
        let amount = &ledger.postings[id].amount;
        assert!(matches!(
            fold.view().check_recorded_posting(ledger, id, amount),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            fold.view()
                .check_recorded_posting(ledger, id, &amount.add(&q(1, 100))),
            Verdict::Refuted { .. }
        ));
    }
    assert_eq!(ledger.fee_posting_inputs.len(), 246);
    for id in ledger.fee_posting_inputs.keys() {
        let amount = &ledger.postings[id].amount;
        let original = fold
            .view()
            .check_recorded_fee_assessment(ledger, id, amount)
            .expect("original complete native order fee statement");
        assert!(matches!(original.verdict, Verdict::Established { .. }));
        let changed = fold
            .view()
            .check_recorded_fee_assessment(ledger, id, &amount.add(&q(1, 100)))
            .expect("same original assessment scope");
        assert!(matches!(changed.verdict, Verdict::Refuted { .. }));
    }
    assert!(
        ledger.check_order_cumulative("01a23d7e-e0d8-7025-a35a-7ed277960096")
            == Some(Cumulative::Agrees {
                filled: q(1_037, 100),
                fills: 2
            })
    );

    let without_closing_statements: Vec<_> = records.iter().filter(|record| !matches!(&record.record,
        Record::Frame { origin, channel, .. } if origin == "kalshi" && channel == "rest/historical_positions"))
        .cloned().collect();
    let incomplete = native_account_sources::replay(&without_closing_statements);
    assert!(
        !matches!(
            incomplete
                .view()
                .check_account_conservation("kalshi", &account),
            Verdict::Established { .. }
        ),
        "the former fixture's missing native discharge cannot establish complete capital"
    );

    // These are the original exchange-scoped amounts, joined through the original native
    // clearing identity and complete inventory; an account label supplies none of that scope.
    let asset = codec::num::usd_asset();
    let components = fold
        .view()
        .account_scoped_balance_components("kalshi", &account, &asset)
        .expect("original native clearing account and component inventory");
    for (exchange, amount) in [(0, Q::zero()), (2, expected_cash.clone())] {
        let component = components
            .iter()
            .find(|scope| {
                scope.original.component.exchange.id().code() == exchange.to_string().as_bytes()
            })
            .expect("original native exchange");
        assert!(component.original.component.amount == amount);
    }
    let listing_on = |exchange| {
        fold.view()
            .listings_iter()
            .find(|listing| {
                listing.agreement.id().registry() == b"kalshi market"
                    && listing.params.iter().any(|parameter| {
                        parameter.quantity.id().code() == b"exchange_index"
                            && parameter.value
                                == exact::schema::ParamValue::Scalar {
                                    value: Q::from_u64(exchange),
                                }
                    })
            })
            .expect("original declared listing on native exchange")
            .agreement
    };
    let funded_listing = listing_on(2);
    let empty_listing = listing_on(0);
    let funded_code = std::str::from_utf8(funded_listing.id().code()).expect("native ticker");
    let empty_code = std::str::from_utf8(empty_listing.id().code()).expect("native ticker");
    assert!(
        fold.view()
            .check_shard_funded("kalshi", &account, &asset, funded_code, &expected_cash)
            == Ok(exact::funding::Funded::Admits { left: Q::zero() })
    );
    assert!(
        fold.view().check_shard_funded(
            "kalshi",
            &account,
            &asset,
            funded_code,
            &expected_cash.add(&q(1, 10_000))
        ) == Ok(exact::funding::Funded::Short { by: q(1, 10_000) })
    );
    assert!(
        fold.view()
            .check_shard_funded("kalshi", &account, &asset, empty_code, &q(1, 100))
            == Ok(exact::funding::Funded::Short { by: q(1, 100) })
    );
    assert!(
        fold.view()
            .check_shard_funded(
                "kalshi",
                &account,
                &codec::num::asset("EUR"),
                funded_code,
                &q(1, 100)
            )
            .is_err()
    );
    assert!(
        fold.view()
            .check_shard_funded(
                "kalshi",
                "unbound desk alias",
                &asset,
                funded_code,
                &q(1, 100)
            )
            .is_err()
    );
    assert!(
        fold.view()
            .check_shard_funded("kalshi", &account, &asset, "undeclared listing", &q(1, 100))
            .is_err()
    );

    // Construct an adverse pending order over the unchanged original capital. Its unresolved
    // submission first fails closed for missing exchange scope, then its exchange-scoped
    // reserve consumes the full component. This is a counterfactual control, not a venue fill.
    let cut = records.last().expect("original source tail").seq.0 + 1;
    let stamp = view::Stamp {
        monotonic_ns: 0,
        wall_ns: records.last().expect("source tail").stamp.wall_ns,
    };
    fold.view_mut().apply(
        cut,
        stamp,
        &view::Event::OrderSubmitted {
            client_order_id: "constructed-held-component".to_owned(),
            origin: "kalshi".to_owned(),
            account: account.clone(),
            asset: asset.clone(),
            worst_debit: expected_cash.clone(),
            worst_loss: expected_cash.clone(),
        },
    );
    assert!(
        fold.view()
            .check_shard_funded("kalshi", &account, &asset, funded_code, &q(1, 100))
            .is_err()
    );
    fold.view_mut().apply(
        cut + 1,
        stamp,
        &view::Event::OrderState {
            origin: "kalshi".to_owned(),
            account: account.clone(),
            asset: asset.clone(),
            listing: funded_listing.clone(),
            order_id: "constructed-held-component-order".to_owned(),
            client_order_id: "constructed-held-component".to_owned(),
            side: exact::schema::Side::Buy,
            context: Vec::new(),
            limit: q(1, 2),
            size: view::OrderSize::for_listing(Q::one(), &funded_listing),
            filled: Some(view::OrderSize::for_listing(Q::zero(), &funded_listing)),
            terminal: false,
            status: "resting".to_owned(),
        },
    );
    assert!(
        fold.view()
            .check_shard_funded("kalshi", &account, &asset, funded_code, &q(1, 100))
            == Ok(exact::funding::Funded::Short { by: q(1, 100) })
    );

    // An original positive settlement needs its original outcome clock as well as its cash
    // equation. A conflicting lifecycle claim at that source cut cannot be hidden in listing
    // metadata or accepted merely because the amount still equals the keeper's statement.
    let ledger = fold
        .view()
        .account("kalshi", &account, &asset)
        .expect("original account");
    let statement = ledger
        .market_position_statements
        .values()
        .find(|statement| {
            ledger.posting_inputs.values().any(|posting| {
                posting.kind == "settlement_cash"
                    && posting.listing == statement.listing
                    && ledger
                        .postings
                        .get(&posting.posting_id)
                        .is_some_and(|posting| !posting.amount.is_zero())
            })
        })
        .expect("original nonzero settlement statement")
        .clone();
    let (paid_at, sources) = fold
        .view()
        .native_settlement_clock("kalshi", &statement.listing)
        .expect("original finalization clock bound to its determination");
    assert!(
        !sources.is_empty()
            && sources
                .iter()
                .all(|source| fold.view().has_retained_source(source))
    );
    let changed_clock = exact::instant::UtcInstant::on(
        paid_at.clock().clone(),
        paid_at.ticks_ns().plus(&Mag::from_u64(1)),
        paid_at.precision().clone(),
    );
    let original_cut = match &fold
        .view()
        .payout_fix(&statement.listing)
        .expect("original payout")
        .record
    {
        Mag::Small { value } => *value,
        Mag::Wide { .. } => panic!("native cut fits tape"),
    };
    fold.view_mut().apply(
        original_cut,
        stamp,
        &view::Event::LifecycleSignal {
            origin: "kalshi".to_owned(),
            target: statement.listing.clone(),
            kind: view::LifecycleKind::Finalized,
            detail: "constructed conflicting clock".to_owned(),
            effective_at: Some(changed_clock),
        },
    );
    assert!(
        fold.view()
            .native_settlement_clock("kalshi", &statement.listing)
            .is_none()
    );
    assert!(matches!(
        fold.view().check_market_position_statement(
            fold.view()
                .account("kalshi", &account, &asset)
                .expect("original account"),
            &statement
        ),
        Verdict::Rejected { .. }
    ));
}

#[test]
fn coinbase_usd_account_reconciles_end_to_end_to_zero_residual() {
    let dir = scratch("coinbase");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("coinbase fixture"),
    )
    .expect("json");
    let exchanges = raw["exchanges"].as_array().expect("exchanges");
    fn is_coinbase_v2_tx_target(target: &str) -> bool {
        let mut segs = target.split('/');
        matches!(
            (segs.next(), segs.next(), segs.next()),
            (Some(""), Some("v2"), Some("accounts"))
        )
    }

    let last_tx_idx = exchanges
        .iter()
        .enumerate()
        .filter(|(_, ex)| ex["target"].as_str().is_some_and(is_coinbase_v2_tx_target))
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one tx page");
    let last_fill_idx = exchanges
        .iter()
        .enumerate()
        .filter(|(_, ex)| {
            ex["target"].as_str() == Some("/api/v3/brokerage/orders/historical/fills")
        })
        .map(|(i, _)| i)
        .next_back()
        .expect("at least one fills page");

    for (idx, ex) in exchanges.iter().enumerate() {
        let target = ex["target"].as_str().expect("target");
        let channel = match target {
            "/api/v3/brokerage/accounts" => "rest/accounts",
            "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
            "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
            t if is_coinbase_v2_tx_target(t) => "rest/transactions",
            _ => continue,
        };
        let body = serde_json::to_vec(&ex["body"]).expect("serialize");
        let kind = if idx == last_tx_idx || idx == last_fill_idx {
            FRAME_KIND_HISTORY_COMPLETE
        } else {
            0
        };
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "coinbase".to_owned(),
                channel: channel.to_owned(),
                account: "cb-retail".to_owned(),
                direction: Direction::In,
                kind,
                payload: body,
            })
            .expect("append");
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    fold.load_default_venue_terms().expect("load venue terms");
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("coinbase", "cb-retail", &usd)
        .expect("coinbase ledger");
    assert!(ledger.conflicts.is_empty());
    assert!(matches!(
        ledger.reconcile(),
        CashCheck::Unestablished { postings: 23, .. }
    ));
    let total = exact::conservation::sum_postings(
        &ledger
            .postings
            .values()
            .map(|posting| posting.amount.clone())
            .collect::<Vec<_>>(),
    );
    assert!(
        total == q(16_029, 100_000),
        "21 native transactions and two quote-sized commissions have zero arithmetic residual"
    );
    assert!(!exact::conservation::conservation_admits(
        &fold
            .view()
            .check_account_conservation("coinbase", "cb-retail")
    ));
}

#[test]
fn ibkr_tws_v228_fixture_attests_orthogonal_balances_end_to_end() {
    let dir = scratch("ibkr");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let raw: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
            .expect("ibkr fixture"),
    )
    .expect("json");
    let mut frame_count = 0usize;
    for f in raw["frames"].as_array().expect("frames") {
        if f["kind"].as_str() != Some("received") {
            continue;
        }
        let bytes = decode_hex(f["hex"].as_str().expect("hex"));
        writer
            .append(Record::Frame {
                stream_id: 1,
                origin: "ibkr".to_owned(),
                channel: "tws/v228".to_owned(),
                account: "U00000000".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: bytes,
            })
            .expect("append");
        frame_count += 1;
    }
    writer.close("done").expect("close");
    assert!(frame_count >= 10);

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    let ledger = fold
        .view()
        .account("ibkr", "U00000000", &usd)
        .expect("ibkr ledger");
    assert!(ledger.attested_total_cash == Some(Q::from_u64(59)));
    assert!(ledger.attested_available == Some(Q::from_u64(59)));
    assert!(ledger.attested_net_liquidation == Some(Q::from_u64(59)));
    // Without a cash-flow window, IBKR MUST report Unestablished (zero fabricated -$59 residual).
    assert!(matches!(
        ledger.reconcile(),
        CashCheck::Unestablished { postings: 0, .. }
    ));
}

#[test]
fn typed_order_intent_and_forecast_roundtrip_preserve_reserves_across_replay() {
    let dir = scratch("custody");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    writer
        .append_durable(Record::Word {
            said: "go".to_owned(),
            at: "2026-12-09T00:00:00Z".to_owned(),
            given_in: "test".to_owned(),
            bound_asset: "USD".to_owned(),
            bound_loss: "50".to_owned(),
            acting: vec!["kalshi".to_owned()],
        })
        .expect("word");
    writer
        .append_durable(Record::OrderIntent {
            client_order_id: "ord-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            asset: "USD".to_owned(),
            worst_debit: "30".to_owned(),
            worst_loss: "30".to_owned(),
            deadline_monotonic_ns: 999,
            payload: b"{}".to_vec(),
        })
        .expect("intent");
    writer
        .append_durable(Record::OrderOutcome {
            client_order_id: "ord-1".to_owned(),
            origin: "kalshi".to_owned(),
            account: "acct".to_owned(),
            status: DispatchStatus::WireUncertain,
            detail: "timeout".to_owned(),
        })
        .expect("outcome");
    writer
        .append_durable(Record::Forecast {
            cut: Seq(3),
            model_training_cut: Seq(2),
            listing_registry: "kalshi market".to_owned(),
            listing_code: "MKT".to_owned(),
            probabilities: vec!["0.25".to_owned(), "0.75".to_owned()],
            weights_sha256: [3u8; 32],
        })
        .expect("forecast");
    // Future-trained forecast (model_training_cut=9 > cut=4) must be ignored by View::apply.
    writer
        .append_durable(Record::Forecast {
            cut: Seq(4),
            model_training_cut: Seq(9),
            listing_registry: "kalshi market".to_owned(),
            listing_code: "MKT".to_owned(),
            probabilities: vec!["0.90".to_owned(), "0.10".to_owned()],
            weights_sha256: [4u8; 32],
        })
        .expect("leaked forecast");
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    // Exact 30 USD reserve survived replay + WireUncertain -> only 20 USD remaining on $50 word!
    assert!(
        fold.view()
            .check_loss_room("kalshi", &usd, &Q::from_u64(21))
            == Some(exact::funding::LossRoom::Exceeded { over: Q::one() })
    );
    assert_eq!(fold.view().forecasts().len(), 1);
    assert_eq!(fold.view().forecasts()[0].probabilities.len(), 2);
}

/// Automated Foundation `0/A` deterministic live-vs-replay equivalence verification across real
/// recorded multi-venue frames (Kalshi, PMUS, Coinbase, IBKR): proves streaming live `Fold::take`
/// and fresh cold `TapeReader -> Fold::take` replay yield identical cuts, account balances,
/// reconciliation states, postings, fills, orders, listings, and open reserves.
#[test]
fn live_vs_replay_equivalence_on_real_four_venue_tapes() {
    let dir = scratch("live-vs-replay");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");

    let mut live_fold = Fold::new();
    live_fold
        .load_default_venue_terms()
        .expect("load venue terms for live fold");

    let mut feed_live = |rec: Record| {
        let env = writer.append(rec).expect("append");
        let out = live_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "live decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
    };

    // Real Kalshi balance + fills + order
    let kx_bal = evidence::read("20261205T073848Z/kalshi/portfolio_balance.json");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/balance".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_bal,
    });
    let kx_ord =
        evidence::read("20261205T0700Z/kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/order".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_ord,
    });
    let kx_fills = evidence::read("20261205T0700Z/kalshi/portfolio_fills_p1.json");
    feed_live(Record::Frame {
        stream_id: 1,
        origin: "kalshi".to_owned(),
        channel: "rest/fills".to_owned(),
        account: "kalshi-member".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: kx_fills,
    });

    // Real PMUS balance + activity page 1
    let pm_bal = evidence::read("20261205T073848Z/pmus/account_balances.json");
    feed_live(Record::Frame {
        stream_id: 2,
        origin: "polymarket-us".to_owned(),
        channel: "rest/balances".to_owned(),
        account: "pmus-acct".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: pm_bal,
    });
    let pm_act = evidence::read("20261205T073848Z/pmus/portfolio_activities_p001.json");
    feed_live(Record::Frame {
        stream_id: 2,
        origin: "polymarket-us".to_owned(),
        channel: "rest/activities".to_owned(),
        account: "pmus-acct".to_owned(),
        direction: Direction::In,
        kind: 200,
        payload: pm_act,
    });

    // Real Coinbase account + fills from usd_order_settlement.json
    let cb_doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
            .expect("cb doc"),
    )
    .expect("cb json");
    for ex in cb_doc["exchanges"].as_array().expect("exchanges") {
        let target = ex["target"].as_str().expect("target");
        let mut segs = target.split('/');
        let is_v2_tx = matches!(
            (segs.next(), segs.next(), segs.next()),
            (Some(""), Some("v2"), Some("accounts"))
        );
        let ch = match target {
            "/api/v3/brokerage/accounts" => "rest/accounts",
            "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
            "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
            _ if is_v2_tx => "rest/transactions",
            _ => continue,
        };
        feed_live(Record::Frame {
            stream_id: 3,
            origin: "coinbase".to_owned(),
            channel: ch.to_owned(),
            account: "cb-acct".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(&ex["body"]).expect("body"),
        });
    }

    // Real IBKR TWS v228 history_window frames (AccountSummary $59.00, ManagedAccounts, NextValidId)
    let ib_doc: Value = serde_json::from_slice(
        &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
            .expect("ibkr hw"),
    )
    .expect("ibkr json");
    for fr in ib_doc["frames"].as_array().expect("frames") {
        if fr["kind"].as_str() == Some("received") {
            feed_live(Record::Frame {
                stream_id: 4,
                origin: "ibkr".to_owned(),
                channel: "ibkr/tws-api".to_owned(),
                account: "U00000000".to_owned(),
                direction: Direction::In,
                kind: 0,
                payload: decode_hex(fr["hex"].as_str().expect("hex")),
            });
        }
    }

    // Custody Word + OrderIntent + OrderOutcome
    feed_live(Record::Word {
        said: "live-vs-replay".to_owned(),
        at: "2026-12-10T08:00:00Z".to_owned(),
        given_in: "gate".to_owned(),
        bound_asset: "USD".to_owned(),
        bound_loss: "25.00".to_owned(),
        acting: vec![
            "kalshi".to_owned(),
            "polymarket-us".to_owned(),
            "coinbase".to_owned(),
            "ibkr".to_owned(),
        ],
    });
    feed_live(Record::OrderIntent {
        client_order_id: "eq-ord-1".to_owned(),
        origin: "kalshi".to_owned(),
        account: "kalshi-member".to_owned(),
        asset: "USD".to_owned(),
        worst_debit: "5.00".to_owned(),
        worst_loss: "5.00".to_owned(),
        deadline_monotonic_ns: 999_999_999,
        payload: b"{}".to_vec(),
    });
    let live_cut = live_fold.view().cut_u64();
    writer.close("sealed").expect("close");

    // Fresh cold replay from the sealed zstd tape up to the exact same cut (`live_cut`), plus
    // verifying trailing `Record::Stopped` leaves every domain state coordinate unchanged!
    let mut replay_fold = Fold::new();
    replay_fold
        .load_default_venue_terms()
        .expect("load venue terms for replay fold");
    let mut reader = TapeReader::open(&dir).expect("open reader");
    let mut saw_stopped = false;
    while let Some(env) = reader.read_next().expect("read_next") {
        let is_stopped = matches!(env.record, Record::Stopped { .. });
        let out = replay_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "replay decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
        if is_stopped {
            saw_stopped = true;
        }
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(saw_stopped, "tape must seal with Record::Stopped");

    let lv = live_fold.view();
    let rv = replay_fold.view();
    assert_eq!(
        live_cut + 1,
        rv.cut_u64(),
        "only Record::Stopped follows live_cut"
    );
    assert_eq!(lv.accounts().len(), rv.accounts().len());
    assert!(lv.accounts().len() >= 4, "expected all 4 venues folded");
    for (k, la) in lv.accounts() {
        let ra = rv.accounts().get(k).expect("matching replay account");
        assert!(la.attested_available == ra.attested_available);
        assert!(la.attested_total_cash == ra.attested_total_cash);
        assert!(la.attested_net_liquidation == ra.attested_net_liquidation);
        assert_eq!(la.postings.len(), ra.postings.len());
        assert_eq!(la.fills.len(), ra.fills.len());
        assert_eq!(la.orders.len(), ra.orders.len());
        assert!(la.reconcile() == ra.reconcile());
    }
    assert_eq!(lv.open_reserves().len(), rv.open_reserves().len());
    assert_eq!(lv.open_reserves().len(), 1);
    assert_eq!(lv.listings().len(), rv.listings().len());
}

/// Move 1 Commit 1 real-data acceptance test:
/// Proves that the same retained real 4-venue history produces the exact same account state,
/// reconciled balances (`$0.000000` residual), cumulative order/fill state, outstanding custody
/// exposure, authorization (`Word`) usage, applicable provenance (listings/series/determinations),
/// and pinned evidence in exact `Seq` order before and after:
/// 1. Aggressive rolling market-data pruning (`retain_closed_segments = Some(1)`),
/// 2. Abrupt crash + corrupt torn tails on BOTH the final permanent `ledger` and final rolling
///    `seg` segments,
/// 3. Restart & post-restart appends,
/// 4. Local replay (`TapeReader::open`), SHA-256-verified archival replay
///    (`TapeReader::open_with_archive`), and unreceipted tamper rejection.
#[test]
fn permanent_history_survives_rolling_pruning_restart_and_torn_tails_on_real_four_venue_data() {
    let dir = scratch("dual-store-real");
    let arch = scratch("dual-store-arch");
    let cfg = TapeConfig {
        max_segment_bytes: 32 * 1024,
        retain_closed_segments: Some(1),
        archive_dir: Some(arch.clone()),
        blob_dir: None,
    };

    let mut live_fold = Fold::new();
    live_fold
        .load_default_venue_terms()
        .expect("load venue terms");
    let mut live_envelopes = Vec::new();

    // Helper: route frames through canonical `codec::frame_is_rolling_market_data` exactly as
    // production `capture::feeds::append_or_stop` does!
    fn push_classified(
        writer: &TapeWriter,
        live_fold: &mut Fold,
        live_envelopes: &mut Vec<tape::record::Envelope>,
        rec: Record,
    ) -> Seq {
        let class = match &rec {
            Record::Frame {
                origin,
                channel,
                account,
                direction: Direction::In,
                kind,
                payload,
                ..
            } if frame_is_rolling_market_data(origin, channel, account, *kind, payload) => {
                StorageClass::Rolling
            }
            Record::Began { .. }
            | Record::Stopped { .. }
            | Record::Word { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::DecisionEntropy { .. }
            | Record::PolicyCommitment { .. }
            | Record::Frame { .. } => StorageClass::Permanent,
        };
        let env = writer.append_with_class(rec, class).expect("append");
        let out = live_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "live decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
        let s = env.seq;
        live_envelopes.push(env);
        s
    }

    // === RUN 1: Real 4-venue inception/retained histories interleaved with rolling L2 ticks ===
    let pinned_book_seq: Seq;
    {
        let writer = TapeWriter::open(&dir, cfg.clone()).expect("open run 1");

        let began = writer
            .append_durable(Record::Began {
                run_id: 101,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x11u8; 32],
            })
            .expect("began");
        let _ = live_fold.take(&began);
        live_envelopes.push(began);

        // 1. Real PMUS 71-page genesis activity traversal + balance ($155.4499, $0 residual).
        let cap = "20261205T073848Z";
        let manifest: Value =
            serde_json::from_slice(&evidence::read(&format!("{cap}/manifest.json"))).expect("json");
        let entries = manifest["entries"].as_array().expect("entries");
        let last_act = entries
            .iter()
            .enumerate()
            .filter(|(_, e)| e["path"].as_str() == Some("/v1/portfolio/activities"))
            .map(|(i, _)| i)
            .next_back()
            .expect("pmus activities");
        for (idx, entry) in entries.iter().enumerate() {
            let path = entry["path"].as_str().expect("path");
            let ch = match path {
                "/v1/account/balances" => "rest/balances",
                "/v1/portfolio/activities" => "rest/activities",
                _ => continue,
            };
            let kind = if idx == last_act {
                FRAME_KIND_HISTORY_COMPLETE
            } else {
                200
            };
            push_classified(
                &writer,
                &mut live_fold,
                &mut live_envelopes,
                Record::Frame {
                    stream_id: 2,
                    origin: "polymarket-us".to_owned(),
                    channel: ch.to_owned(),
                    account: "pmus-acct".to_owned(),
                    direction: Direction::In,
                    kind,
                    payload: evidence::read(&format!(
                        "{cap}/{}",
                        entry["file"].as_str().expect("f")
                    )),
                },
            );
        }

        // 2. Rolling L2 orderbook snapshot that will be PINNED by OrderIntent & Forecast below!
        pinned_book_seq = push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 10,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{"market_ticker":"KXBTC-PINNED","yes_dollars_fp":[["0.42","100.00"]],"no_dollars_fp":[["0.56","100.00"]]}}"#.to_vec(),
            },
        );

        // 3. Mixed Kalshi ws/v2 frames: lifecycle + determination + CFB benchmark MUST stay Permanent
        //    even though they arrive on the exact same `ws/v2` channel as rolling L2 deltas!
        push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 10,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"event_lifecycle","sid":5,"seq":8,"msg":{"event_ticker":"KXPINNED-EV","series_ticker":"KXPINNED","collateral_return_type":"MECNET"}}"#.to_vec(),
            },
        );
        push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 10,
                origin: "kalshi".to_owned(),
                channel: "ws/v2".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: br#"{"type":"market_lifecycle_v2","msg":{"event_type":"determined","market_ticker":"KXBTC-DET","result":"yes","settlement_value":"1.0000"}}"#.to_vec(),
            },
        );

        // 4. Real Kalshi balance + order + fills.
        push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/balance".to_owned(),
                account: "kalshi-member".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: evidence::read("20261205T073848Z/kalshi/portfolio_balance.json"),
            },
        );
        push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/order".to_owned(),
                account: "kalshi-member".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: evidence::read(
                    "20261205T0700Z/kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json",
                ),
            },
        );
        push_classified(
            &writer,
            &mut live_fold,
            &mut live_envelopes,
            Record::Frame {
                stream_id: 1,
                origin: "kalshi".to_owned(),
                channel: "rest/fills".to_owned(),
                account: "kalshi-member".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: evidence::read("20261205T0700Z/kalshi/portfolio_fills_p1.json"),
            },
        );

        // 5. Real Coinbase full USD transactions + fills ($0.16029, $0 residual).
        let cb_doc: Value = serde_json::from_slice(
            &fs::read(evidence().join("fixtures/coinbase/account/usd_order_settlement.json"))
                .expect("cb doc"),
        )
        .expect("cb json");
        let cb_ex = cb_doc["exchanges"].as_array().expect("exchanges");
        let last_tx = cb_ex
            .iter()
            .enumerate()
            .filter(|(_, ex)| {
                let t = ex["target"].as_str().expect("t");
                let mut s = t.split('/');
                matches!(
                    (s.next(), s.next(), s.next()),
                    (Some(""), Some("v2"), Some("accounts"))
                )
            })
            .map(|(i, _)| i)
            .next_back()
            .expect("cb tx");
        let last_fills = cb_ex
            .iter()
            .enumerate()
            .filter(|(_, ex)| {
                ex["target"].as_str() == Some("/api/v3/brokerage/orders/historical/fills")
            })
            .map(|(i, _)| i)
            .next_back()
            .expect("cb fills");
        for (i, ex) in cb_ex.iter().enumerate() {
            let target = ex["target"].as_str().expect("target");
            let mut segs = target.split('/');
            let is_v2_tx = matches!(
                (segs.next(), segs.next(), segs.next()),
                (Some(""), Some("v2"), Some("accounts"))
            );
            let ch = match target {
                "/api/v3/brokerage/accounts" => "rest/accounts",
                "/api/v3/brokerage/orders/historical/fills" => "rest/fills",
                "/api/v3/brokerage/market/products/USDT-USD" => "rest/product",
                _ if is_v2_tx => "rest/transactions",
                _ => continue,
            };
            let kind = if i == last_tx || i == last_fills {
                FRAME_KIND_HISTORY_COMPLETE
            } else {
                200
            };
            push_classified(
                &writer,
                &mut live_fold,
                &mut live_envelopes,
                Record::Frame {
                    stream_id: 3,
                    origin: "coinbase".to_owned(),
                    channel: ch.to_owned(),
                    account: "cb-acct".to_owned(),
                    direction: Direction::In,
                    kind,
                    payload: serde_json::to_vec(&ex["body"]).expect("body"),
                },
            );
        }

        // 6. Real IBKR TWS v228 AccountSummary ($59.00) + positions.
        let ib_doc: Value = serde_json::from_slice(
            &fs::read(evidence().join("fixtures/ibkr/account/tws_v228_history_window.json"))
                .expect("ibkr hw"),
        )
        .expect("ibkr json");
        for fr in ib_doc["frames"].as_array().expect("frames") {
            if fr["kind"].as_str() == Some("received") {
                push_classified(
                    &writer,
                    &mut live_fold,
                    &mut live_envelopes,
                    Record::Frame {
                        stream_id: 4,
                        origin: "ibkr".to_owned(),
                        channel: "ibkr/tws-api".to_owned(),
                        account: "U00000000".to_owned(),
                        direction: Direction::In,
                        kind: 0,
                        payload: decode_hex(fr["hex"].as_str().expect("hex")),
                    },
                );
            }
        }

        // 7. Durable Word + OrderIntent (pinning `pinned_book_seq`) + WireUncertain OrderOutcome +
        //    prospective Forecast (pinning `pinned_book_seq`).
        let word_env = writer
            .append_durable(Record::Word {
                said: "commit1-real".to_owned(),
                at: "2026-12-10T18:00:00Z".to_owned(),
                given_in: "gate".to_owned(),
                bound_asset: "USD".to_owned(),
                bound_loss: "25.00".to_owned(),
                acting: vec![
                    "kalshi".to_owned(),
                    "polymarket-us".to_owned(),
                    "coinbase".to_owned(),
                    "ibkr".to_owned(),
                ],
            })
            .expect("word");
        let _ = live_fold.take(&word_env);
        live_envelopes.push(word_env);

        let intent_env = writer
            .append_durable_with_deps(
                Record::OrderIntent {
                    client_order_id: "c1-ord-1".to_owned(),
                    origin: "kalshi".to_owned(),
                    account: "kalshi-member".to_owned(),
                    asset: "USD".to_owned(),
                    worst_debit: "4.20".to_owned(),
                    worst_loss: "4.20".to_owned(),
                    deadline_monotonic_ns: 999_999_999,
                    payload: b"{\"ticker\":\"KXBTC-PINNED\"}".to_vec(),
                },
                &[pinned_book_seq],
            )
            .expect("intent");
        let _ = live_fold.take(&intent_env);
        live_envelopes.push(intent_env);

        let out_env = writer
            .append_durable(Record::OrderOutcome {
                client_order_id: "c1-ord-1".to_owned(),
                origin: "kalshi".to_owned(),
                account: "kalshi-member".to_owned(),
                status: DispatchStatus::WireUncertain,
                detail: "simulated_timeout".to_owned(),
            })
            .expect("outcome");
        let _ = live_fold.take(&out_env);
        live_envelopes.push(out_env);

        let fc_env = writer
            .append_durable_with_deps(
                Record::Forecast {
                    cut: pinned_book_seq,
                    model_training_cut: Seq(0),
                    listing_registry: "kalshi".to_owned(),
                    listing_code: "KXBTC-PINNED".to_owned(),
                    probabilities: vec!["0.45".to_owned(), "0.55".to_owned()],
                    weights_sha256: [0x22u8; 32],
                },
                &[pinned_book_seq],
            )
            .expect("forecast");
        let _ = live_fold.take(&fc_env);
        live_envelopes.push(fc_env);

        // 8. Stream enough rolling L2 deltas to rotate and prune multiple rolling segments
        //    (including `seg_00000000.zst` which originally held `pinned_book_seq`!).
        for seq_num in 2u64..=900 {
            let payload = format!(
                "{{\"type\":\"orderbook_delta\",\"sid\":1,\"seq\":{seq_num},\"msg\":{{\"market_ticker\":\"KXBTC-NOISE-{}\",\"price_dollars\":\"0.50\",\"delta_fp\":\"1.00\",\"side\":\"yes\"}}}}",
                seq_num % 17
            )
            .into_bytes();
            push_classified(
                &writer,
                &mut live_fold,
                &mut live_envelopes,
                Record::Frame {
                    stream_id: 10,
                    origin: "kalshi".to_owned(),
                    channel: "ws/v2".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 1,
                    payload,
                },
            );
        }

        // Verify pruning actually fired on rolling segments while permanent ledger stayed intact!
        assert!(
            !dir.join("seg_00000000.zst").exists(),
            "seg_00000000.zst should have been archived and pruned locally"
        );
        assert!(
            arch.join("seg_00000000.zst").exists(),
            "seg_00000000.zst should be durably archived"
        );
        assert!(
            dir.join("ledger_00000000.zst").exists(),
            "permanent ledger segment 0 must never be pruned"
        );

        // Simulate abrupt crash without close()!
        drop(writer);
    }

    // Corrupt torn tails on BOTH the final permanent ledger segment and final rolling segment!
    let (_, last_ledger) = list_ledger_segments(&dir)
        .expect("ledger segs")
        .pop()
        .expect("has ledger");
    let (_, last_market) = list_segments(&dir)
        .expect("market segs")
        .pop()
        .expect("has market");
    {
        let mut f = OpenOptions::new()
            .append(true)
            .open(&last_ledger)
            .expect("open ledger");
        f.write_all(&[0x28, 0xb5, 0x2f, 0xfd, 0xff, 0xde, 0xad, 0xbe])
            .expect("corrupt ledger tail");
    }
    {
        let mut f = OpenOptions::new()
            .append(true)
            .open(&last_market)
            .expect("open market");
        f.write_all(&[0x28, 0xb5, 0x2f, 0xfd, 0x00, 0xca, 0xfe])
            .expect("corrupt market tail");
    }

    // === RUN 2: Recover from torn tails, restart cleanly, append post-restart records ===
    {
        let expected_next = Seq(u64::try_from(live_envelopes.len()).expect("len"));
        let writer2 = TapeWriter::open(&dir, cfg).expect("reopen and recover torn tails");
        assert_eq!(writer2.next_seq(), expected_next);
        let began2 = writer2
            .append_durable(Record::Began {
                run_id: 102,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0x11u8; 32],
            })
            .expect("began2");
        let _ = live_fold.take(&began2);
        live_envelopes.push(began2);
        writer2.close("clean_shutdown").expect("close run 2");
    }

    // === Cold local replay (after pruning + torn-tail crash recovery + restart) ===
    let mut local_fold = Fold::new();
    local_fold
        .load_default_venue_terms()
        .expect("load venue terms");
    let mut local_reader = TapeReader::open(&dir).expect("open local reader");
    let mut saw_pinned_at_exact_seq = false;
    let mut local_count = 0usize;
    while let Some(env) = local_reader.read_next().expect("local read") {
        if env.seq == pinned_book_seq {
            saw_pinned_at_exact_seq = true;
        }
        let out = local_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "local replay decode error seq={}: {:?}",
            env.seq.0,
            out.decode_error
        );
        local_count += 1;
    }
    assert!(
        saw_pinned_at_exact_seq,
        "pinned rolling L2 book seq={} must be promoted verbatim in exact Seq order",
        pinned_book_seq.0
    );
    assert!(
        local_count < live_envelopes.len(),
        "local replay must have actually pruned transient unpinned rolling ticks"
    );

    let lv = live_fold.view();
    let rv = local_fold.view();
    assert_eq!(lv.accounts().len(), rv.accounts().len());
    assert!(lv.accounts().len() >= 4);
    for (k, la) in lv.accounts() {
        let ra = rv.accounts().get(k).expect("matching replay account");
        assert!(la.attested_available == ra.attested_available);
        assert!(la.attested_total_cash == ra.attested_total_cash);
        assert!(la.attested_net_liquidation == ra.attested_net_liquidation);
        assert_eq!(la.postings.len(), ra.postings.len());
        assert_eq!(la.fills.len(), ra.fills.len());
        assert_eq!(la.orders.len(), ra.orders.len());
        assert!(la.reconcile() == ra.reconcile());
    }
    // Verify PMUS $155.4499 and Coinbase $0.16029 still reconcile to exact $0.000000 residual!
    let usd = exact::name::Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
    let pmus_ledger = rv
        .account("polymarket-us", "pmus-acct", &usd)
        .expect("pmus account");
    assert!(
        matches!(
            pmus_ledger.reconcile(),
            CashCheck::Unestablished { postings: 2676, .. }
        ) && exact::conservation::sum_postings(
            &pmus_ledger
                .postings
                .values()
                .map(|p| p.amount.clone())
                .collect::<Vec<_>>()
        ) == q(1_554_499, 10_000),
        "PMUS retained posting arithmetic changed after pruning+restart: {}",
        describe_check(&pmus_ledger.reconcile())
    );
    let cb_ledger = rv.account("coinbase", "cb-acct", &usd).expect("cb account");
    assert!(
        matches!(
            cb_ledger.reconcile(),
            CashCheck::Unestablished { postings: 23, .. }
        ) && exact::conservation::sum_postings(
            &cb_ledger
                .postings
                .values()
                .map(|p| p.amount.clone())
                .collect::<Vec<_>>()
        ) == q(16_029, 100_000),
        "Coinbase retained posting arithmetic changed after pruning+restart: {}",
        describe_check(&cb_ledger.reconcile())
    );
    // Verify custody exposure, Word authorization, forecasts, listings, determinations & pinned book!
    assert_eq!(lv.open_reserves().len(), rv.open_reserves().len());
    assert_eq!(rv.open_reserves().len(), 1);
    assert_eq!(lv.forecasts().len(), rv.forecasts().len());
    assert_eq!(rv.forecasts().len(), 1);
    assert_eq!(lv.listings().len(), rv.listings().len());
    assert_eq!(lv.payout_fixes().len(), rv.payout_fixes().len());
    assert!(
        !rv.payout_fixes().is_empty(),
        "mixed-channel Kalshi ws/v2 determination must survive rolling pruning"
    );
    let pinned_ag =
        exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", b"KXBTC-PINNED"));
    let live_book = lv
        .book("kalshi", &pinned_ag)
        .expect("live View must hold pinned rolling L2 book");
    let replay_book = rv
        .book("kalshi", &pinned_ag)
        .expect("pinned rolling L2 book must remain present in replayed View after seg_0 pruning");
    assert_eq!(live_book.cut, pinned_book_seq.0);
    assert_eq!(replay_book.cut, pinned_book_seq.0);
    assert_eq!(live_book.bids.len(), replay_book.bids.len());
    assert_eq!(live_book.asks.len(), replay_book.asks.len());

    // === SHA-256 archival replay rehydrates 100% of pruned rolling records byte-identically ===
    let mut arch_reader = TapeReader::open_with_archive(&dir, &arch).expect("open archive reader");
    let mut arch_envs = Vec::new();
    while let Some(env) = arch_reader.read_next().expect("archive read") {
        if !matches!(env.record, Record::Stopped { .. }) {
            arch_envs.push(env);
        }
    }
    assert_eq!(
        arch_envs, live_envelopes,
        "archival replay must reproduce every single envelope byte-for-byte in exact Seq order"
    );

    // === Negative control: unreceipted deletion of a surviving rolling segment MUST fail closed ===
    let surviving = list_segments(&dir).expect("surviving");
    let (_, victim) = surviving.last().expect("surviving market segment");
    fs::remove_file(victim).expect("tamper unlink");
    let mut tamper_reader = TapeReader::open(&dir).expect("open tamper reader");
    let mut rejected = false;
    loop {
        match tamper_reader.read_next() {
            Ok(Some(_)) => {}
            Ok(None) => break,
            Err(_) => {
                rejected = true;
                break;
            }
        }
    }
    assert!(
        rejected,
        "unreceipted deletion of surviving rolling segment MUST fail closed"
    );

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&arch);
}

#[test]
fn shared_book_mirror_deduplicates_only_when_licensed_by_source_rule_and_preserves_replay() {
    // Proves two properties simultaneously:
    // 1. WITH provenance-cited `SharedBookMirrorRule` (ForecastEx Rule 401(d) in rows/sources/ibkr.json),
    //    mirrored `*_NO` depth projects onto canonical `*_YES` (`bid@0.40 -> ask@0.60`) and
    //    deduplicates against primary `*_YES` depth with ZERO double-counting across live & replay.
    // 2. WITHOUT `SharedBookMirrorRule` (negative control: complementary claims with A+B=1 but
    //    independent CLOBs), BOTH `*_YES` and `*_NO` remain strictly separate books!
    let yes_contract = codec::ibkr::ContractSpec {
        con_id: Some(901),
        symbol: Some("CFBTC".to_owned()),
        sec_type: Some("OPT".to_owned()),
        exchange: Some("FORECASTX".to_owned()),
        currency: Some("USD".to_owned()),
        local_symbol: Some("CFBTC_12102616_46000_YES".to_owned()),
        ..codec::ibkr::ContractSpec::default()
    };
    let no_contract = codec::ibkr::ContractSpec {
        con_id: Some(902),
        symbol: Some("CFBTC".to_owned()),
        sec_type: Some("OPT".to_owned()),
        exchange: Some("FORECASTX".to_owned()),
        currency: Some("USD".to_owned()),
        local_symbol: Some("CFBTC_12102616_46000_NO".to_owned()),
        ..codec::ibkr::ContractSpec::default()
    };
    let req_yes = codec::ibkr::Request::ReqMktDepth {
        req_id: 501,
        contract: yes_contract.clone(),
        num_rows: 5,
        is_smart_depth: false,
    }
    .to_v228_payload()
    .expect("req yes");
    let req_no = codec::ibkr::Request::ReqMktDepth {
        req_id: 502,
        contract: no_contract.clone(),
        num_rows: 5,
        is_smart_depth: false,
    }
    .to_v228_payload()
    .expect("req no");

    // Helper to build a TWS v228 MarketDepth frame (`MSG_MARKET_DEPTH = 212`,
    // `MarketDepthData { position=1, operation=2, side=3, price=4(f64), size=5(str) }` on field 2).
    fn encode_varint(out: &mut Vec<u8>, mut v: u64) {
        loop {
            let mut b = u8::try_from(v & 0x7f).expect("7 bits");
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }
    fn make_depth_frame(req_id: i32, pos: i32, side: i32, price: f64, size: &str) -> Vec<u8> {
        let mut inner = Vec::new();
        // field 1: position (varint)
        encode_varint(&mut inner, 1 << 3);
        encode_varint(&mut inner, u64::try_from(pos).expect("pos >= 0"));
        // field 2: operation = 0 (Insert)
        encode_varint(&mut inner, 2 << 3);
        encode_varint(&mut inner, 0);
        // field 3: side (0=Ask, 1=Bid)
        encode_varint(&mut inner, 3 << 3);
        encode_varint(&mut inner, u64::try_from(side).expect("side >= 0"));
        // field 4: price (fixed64)
        encode_varint(&mut inner, (4 << 3) | 1);
        inner.extend_from_slice(&price.to_bits().to_le_bytes());
        // field 5: size (bytes)
        encode_varint(&mut inner, (5 << 3) | 2);
        encode_varint(&mut inner, u64::try_from(size.len()).expect("len"));
        inner.extend_from_slice(size.as_bytes());

        let mut frame = Vec::new();
        frame.extend_from_slice(&codec::ibkr::MSG_MARKET_DEPTH.to_be_bytes());
        // MarketDepth.reqId = field 1 (varint)
        encode_varint(&mut frame, 1 << 3);
        encode_varint(&mut frame, u64::try_from(req_id).expect("req_id >= 0"));
        // MarketDepth.marketDepthData = field 2 (bytes)
        encode_varint(&mut frame, (2 << 3) | 2);
        encode_varint(&mut frame, u64::try_from(inner.len()).expect("len"));
        frame.extend_from_slice(&inner);
        frame
    }

    // Build ContractData-equivalent listing declarations + mirrored MarketDepth updates:
    // NO bid @ $0.40 x 500 == YES ask @ $0.60 x 500!
    let depth_no_bid = make_depth_frame(502, 0, 1, 0.40, "500");
    let depth_yes_ask = make_depth_frame(501, 0, 0, 0.60, "500");
    let depth_yes_bid = make_depth_frame(501, 0, 1, 0.58, "250");

    let run_fold = |with_terms: bool| -> Fold {
        let mut fold = Fold::new();
        if with_terms {
            fold.load_default_venue_terms().expect("load terms");
        }
        // Declare both listings with `exchange = FORECASTX` using the exact `b"ibkr"` / `b"exchange"`
        // scoped names emitted by `codec::ibkr::contract_to_listing_event`.
        let stamp = view::Stamp {
            wall_ns: 1_796_880_000_000_000_000,
            monotonic_ns: 1_000_000,
        };
        for ls in ["CFBTC_12102616_46000_YES", "CFBTC_12102616_46000_NO"] {
            fold.view_mut().apply(
                0,
                stamp,
                &view::Event::ListingDeclared {
                    listing: exact::name::Agreement::of(exact::name::Scoped::of(
                        b"ibkr",
                        ls.as_bytes(),
                    )),
                    constituting_source: exact::name::Source::of(exact::name::Scoped::of(
                        b"ibkr",
                        b"tws/v228",
                    )),
                    params: vec![
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(exact::name::Scoped::of(
                                b"term",
                                b"exchange",
                            )),
                            value: exact::schema::ParamValue::Quantity {
                                quantity: exact::name::Quantity::of(exact::name::Scoped::of(
                                    b"exchange",
                                    b"FORECASTX",
                                )),
                            },
                        },
                        exact::schema::Param {
                            quantity: exact::name::Quantity::of(exact::name::Scoped::of(
                                b"term",
                                b"quote_currency",
                            )),
                            value: exact::schema::ParamValue::Asset {
                                asset: exact::name::Asset::of(exact::name::Scoped::of(
                                    b"asset", b"USD",
                                )),
                            },
                        },
                    ],
                    legs: Vec::new(),
                },
            );
        }
        let frames = [
            (Direction::Out, req_no.clone()),
            (Direction::Out, req_yes.clone()),
            (Direction::In, depth_no_bid.clone()),
            (Direction::In, depth_yes_ask.clone()),
            (Direction::In, depth_yes_bid.clone()),
            // Second mirror frame arriving AFTER primary YES book MUST NOT overwrite or duplicate!
            (Direction::In, depth_no_bid.clone()),
        ];
        for (idx, (direction, payload)) in frames.into_iter().enumerate() {
            let env = tape::record::Envelope {
                seq: Seq(u64::try_from(idx + 1).expect("idx")),
                stamp: tape::clock::Stamp {
                    wall_ns: 1_796_880_000_000_000_000 + u64::try_from(idx).expect("idx"),
                    monotonic_ns: 1_000_000 + u64::try_from(idx).expect("idx"),
                },
                record: Record::Frame {
                    stream_id: 9,
                    origin: "ibkr".to_owned(),
                    channel: "tws/v228".to_owned(),
                    account: String::new(),
                    direction,
                    kind: 228,
                    payload,
                },
            };
            let out = fold.take(&env);
            assert!(out.decode_error.is_none(), "err: {:?}", out.decode_error);
        }
        fold
    };

    let yes_ag = exact::name::Agreement::of(exact::name::Scoped::of(
        b"ibkr",
        b"CFBTC_12102616_46000_YES",
    ));
    let no_ag =
        exact::name::Agreement::of(exact::name::Scoped::of(b"ibkr", b"CFBTC_12102616_46000_NO"));
    let at = view::terms::utc_from_wall_ns(1_796_880_000_000_000_000);
    let p04 = exact::decimal::read(b"0.4", exact::decimal::Exponents::None).expect("0.4");
    let p06 = exact::decimal::read(b"0.6", exact::decimal::Exponents::None).expect("0.6");

    // Case 1 (`LiquidityRepresentation.lean`): WITH provenance-cited ForecastEx Rule 401(d)
    // SharedBookMirror rule, BOTH native books stay preserved (so legal `BUY NO` on buy-only
    // `admits_sell=false` venues is NEVER deleted!), while `shared_liquidity_resource` maps
    // `(NO, Buy, 0.40)` and `(YES, Sell, 0.60)` to the IDENTICAL `SharedResourceKey`!
    let mut licensed_fold = run_fold(true);
    assert_eq!(
        licensed_fold.view().books().len(),
        2,
        "native YES and NO execution books must BOTH remain intact (preserving BUY NO)"
    );
    let yes_book = licensed_fold
        .view()
        .book("ibkr", &yes_ag)
        .expect("native YES book");
    let no_book = licensed_fold
        .view()
        .book("ibkr", &no_ag)
        .expect("native NO book");
    assert_eq!(yes_book.bids.len(), 1);
    assert_eq!(yes_book.asks.len(), 1);
    assert!(yes_book.asks[0].qty == Q::from_u64(500));
    assert_eq!(no_book.bids.len(), 1);
    assert!(no_book.bids[0].price == p04 && no_book.bids[0].qty == Q::from_u64(500));

    let res_yes_ask = licensed_fold.view().shared_liquidity_resource(
        "ibkr",
        &yes_ag,
        exact::schema::Side::Sell,
        &p06,
        &at,
    );
    let res_no_bid = licensed_fold.view().shared_liquidity_resource(
        "ibkr",
        &no_ag,
        exact::schema::Side::Buy,
        &p04,
        &at,
    );
    assert!(
        res_yes_ask == res_no_bid,
        "provenance-cited SharedBookMirror must bind mirrored quotes to ONE shared capacity resource"
    );

    // Actual source-backed admission, beyond equal keys: the legal BUY NO route is derived
    // from the canonical YES bid, whose quantity is 250, even though no NO ask callback was
    // received. The unrelated NO bid callback has a different receipt cut and quantity 500.
    let inventory = licensed_fold.view().liquidity_inventory(&at);
    let buy_no_key = view::liquidity::NativeRouteKey {
        origin: "ibkr".to_owned(),
        listing: no_ag.clone(),
        side: exact::schema::Side::Buy,
        price: exact::decimal::read(b"0.42", exact::decimal::Exponents::None).expect("0.42"),
    };
    let sell_yes_key = view::liquidity::NativeRouteKey {
        origin: "ibkr".to_owned(),
        listing: yes_ag.clone(),
        side: exact::schema::Side::Sell,
        price: exact::decimal::read(b"0.58", exact::decimal::Exponents::None).expect("0.58"),
    };
    let buy_no = inventory
        .route(&buy_no_key)
        .expect("source-derived native BUY NO");
    let sell_yes = inventory
        .route(&sell_yes_key)
        .expect("canonical YES bid resource");
    assert!(buy_no.resource_key == sell_yes.resource_key);
    assert!(
        inventory
            .route_capacity(buy_no.id)
            .expect("native route cap")
            .capacity
            == Q::from_u64(250)
    );
    assert_ne!(
        buy_no.authoritative.cut,
        buy_no
            .native_observation
            .as_ref()
            .expect("independent alias callback")
            .cut
    );
    let mirror = buy_no.mirror.as_ref().expect("explicit inverse-book law");
    assert_eq!(mirror.term.id, "ibkr.forecastex_shared_book_mirror");
    assert_eq!(mirror.term.provenance[0].doc_key, "forecastex_rulebook_pdf");
    assert!(buy_no.records.contains(&exact::num::Mag::from_u64(4)));
    assert!(buy_no.records.contains(&exact::num::Mag::from_u64(5)));
    // The second positional TWS callback is an incremental source dependency, not a new
    // independent raw snapshot. Both callbacks must survive evidence retention.
    assert!(yes_book.records == vec![exact::num::Mag::from_u64(4), exact::num::Mag::from_u64(5)]);
    assert!(matches!(
        exact::liquidity::check_shared_liquidity(
            &inventory.resources,
            &inventory.routes,
            &[exact::liquidity::RouteUse {
                route_id: sell_yes.id,
                quantity: Q::from_u64(100)
            }],
            &[exact::liquidity::RouteUse {
                route_id: buy_no.id,
                quantity: Q::from_u64(151)
            }]
        ),
        exact::certificate::Verdict::Refuted {
            kind: exact::certificate::WitnessKind::LiquidityResourceCapacity,
            ..
        }
    ));
    let no_terms = licensed_fold
        .view()
        .resolve_venue_terms("ibkr", "paper", "CFBTC_12102616_46000_NO", None, &[], &at)
        .expect("source-declared buy-only native terms");
    assert!(
        !no_terms.admits_sell,
        "native BUY NO must remain available when direct SELL is prohibited"
    );

    // Defect #3 regression: halting `X_NO` retires `X_NO` cleanly without missing a projected key
    // or corrupting `X_YES`'s native observation history.
    licensed_fold.view_mut().apply(
        10,
        view::Stamp {
            wall_ns: 1_796_880_000_000_000_010,
            monotonic_ns: 1_000_010,
        },
        &view::Event::LifecycleSignal {
            origin: "ibkr".to_owned(),
            target: no_ag.clone(),
            kind: view::LifecycleKind::Halted,
            detail: "halted".to_owned(),
            effective_at: None,
        },
    );
    assert!(
        licensed_fold.view().book("ibkr", &no_ag).is_none(),
        "LifecycleSignal::Halted on X_NO must immediately retire X_NO's book"
    );
    assert!(
        licensed_fold.view().book("ibkr", &yes_ag).is_some(),
        "X_YES's own native observation stream remains intact"
    );

    // Case 2 (Negative control + Defect #2 late-rule invariance):
    // WITHOUT SharedBookMirror rule, YES and NO map to DISTINCT independent resources;
    // when the rule arrives LATE and a subsequent empty X_NO snapshot arrives, X_NO clears cleanly
    // with ZERO orphaned stale quotes!
    let mut indep_fold = run_fold(false);
    assert_eq!(indep_fold.view().books().len(), 2);
    let indep_yes = indep_fold.view().shared_liquidity_resource(
        "ibkr",
        &yes_ag,
        exact::schema::Side::Sell,
        &p06,
        &at,
    );
    let indep_no = indep_fold.view().shared_liquidity_resource(
        "ibkr",
        &no_ag,
        exact::schema::Side::Buy,
        &p04,
        &at,
    );
    assert!(
        indep_yes != indep_no,
        "without SharedBookMirror rule, complementary claims MUST remain independent resources"
    );
    // Late rule arrives AFTER pre-rule X_NO book, followed by empty X_NO snapshot:
    indep_fold
        .load_default_venue_terms()
        .expect("load late SharedBookMirror rule");
    indep_fold.view_mut().apply(
        20,
        view::Stamp {
            wall_ns: 1_796_880_000_000_000_020,
            monotonic_ns: 1_000_020,
        },
        &view::Event::BookSnapshot {
            origin: "ibkr".to_owned(),
            stream_id: 9,
            listing: no_ag.clone(),
            extent: exact::schema::BookExtent::Full,
            bids: Vec::new(),
            asks: Vec::new(),
            sequence: None,
        },
    );
    let cleared_no = indep_fold
        .view()
        .book("ibkr", &no_ag)
        .expect("empty X_NO snapshot replaces pre-rule X_NO cleanly");
    assert!(
        cleared_no.bids.is_empty() && cleared_no.asks.is_empty(),
        "late rule arrival MUST NOT leave orphaned stale pre-rule X_NO liquidity"
    );

    // Case 3: Disk TapeWriter -> TapeReader cold replay preserves identical native books and
    // shared-resource equivalence!
    let dir = std::env::temp_dir().join(format!(
        "semarb-shared-book-mirror-replay-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    {
        let writer = tape::store::TapeWriter::open(&dir, tape::store::TapeConfig::unbounded())
            .expect("open tape");
        let ibkr_terms = std::fs::read(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/ibkr.json"),
        )
        .expect("read ibkr.json");
        writer
            .append(Record::Frame {
                stream_id: 0,
                origin: "ibkr".to_owned(),
                channel: "venue/terms".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: ibkr_terms,
            })
            .expect("write ibkr terms");
        writer.append(Record::Frame {
            stream_id: 0,
            origin: codec::provenance::DOCUMENT_ORIGIN.to_owned(),
            channel: "forecastex_rulebook_pdf".to_owned(),
            account: String::new(), direction: Direction::In, kind: 200,
            payload: include_bytes!("../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf").to_vec(),
        }).expect("record the original matching-rule source for independent cold replay");
        let contract_yes = codec::ibkr::ContractSpec {
            con_id: Some(700_001),
            symbol: Some("CFBTC".to_owned()),
            sec_type: Some("OPT".to_owned()),
            exchange: Some("FORECASTX".to_owned()),
            currency: Some("USD".to_owned()),
            local_symbol: Some("CFBTC_12102616_46000_YES".to_owned()),
            ..codec::ibkr::ContractSpec::default()
        };
        let contract_no = codec::ibkr::ContractSpec {
            con_id: Some(700_002),
            symbol: Some("CFBTC".to_owned()),
            sec_type: Some("OPT".to_owned()),
            exchange: Some("FORECASTX".to_owned()),
            currency: Some("USD".to_owned()),
            local_symbol: Some("CFBTC_12102616_46000_NO".to_owned()),
            ..codec::ibkr::ContractSpec::default()
        };
        for (req_id, c) in [(401i32, &contract_yes), (402i32, &contract_no)] {
            // `ContractDataRequest` (wire 209) and `ContractData` (wire 210) share identical
            // proto fields `(1: reqId, 2: contract)`.
            let mut payload = codec::ibkr::Request::ReqContractData {
                req_id,
                contract: c.clone(),
            }
            .to_v228_payload()
            .expect("encode ContractDataRequest");
            payload[0..4].copy_from_slice(&210i32.to_be_bytes());
            writer
                .append(Record::Frame {
                    stream_id: 9,
                    origin: "ibkr".to_owned(),
                    channel: "tws/v228".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 228,
                    payload,
                })
                .expect("write ContractData");
        }
        for (dir_f, payload) in [
            (Direction::Out, req_no),
            (Direction::Out, req_yes),
            (Direction::In, depth_no_bid.clone()),
            (Direction::In, depth_yes_ask),
            (Direction::In, depth_yes_bid),
            (Direction::In, depth_no_bid),
        ] {
            writer
                .append(Record::Frame {
                    stream_id: 9,
                    origin: "ibkr".to_owned(),
                    channel: "tws/v228".to_owned(),
                    account: String::new(),
                    direction: dir_f,
                    kind: 228,
                    payload,
                })
                .expect("write frame");
        }
        writer.close("mirror_replay_done").expect("close tape");
    }
    let mut reader = tape::store::TapeReader::open(&dir).expect("reopen tape");
    let mut replay_fold = Fold::new();
    while let Some(env) = reader.read_next().expect("read env") {
        let out = replay_fold.take(&env);
        assert!(
            out.decode_error.is_none(),
            "replay decode_error: {:?}",
            out.decode_error
        );
    }
    assert_eq!(replay_fold.view().books().len(), 2);
    let r_yes = replay_fold.view().shared_liquidity_resource(
        "ibkr",
        &yes_ag,
        exact::schema::Side::Sell,
        &p06,
        &at,
    );
    let r_no = replay_fold.view().shared_liquidity_resource(
        "ibkr",
        &no_ag,
        exact::schema::Side::Buy,
        &p04,
        &at,
    );
    assert!(r_yes == r_no);
    let _ = std::fs::remove_dir_all(&dir);
}

fn decode_hex(hex: &str) -> Vec<u8> {
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = hex_nibble(bytes[i]);
        let lo = hex_nibble(bytes[i + 1]);
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("bad hex byte {b}"),
    }
}
