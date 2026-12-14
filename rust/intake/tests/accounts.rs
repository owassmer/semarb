//! Real retained exchange account tie-outs across all four connected venues, run end-to-end
//! through `TapeWriter -> TapeReader -> Fold::take -> View`:
//! - Polymarket US: 71-page cursor-to-EOF activity traversal -> $155.4499 (2,676 postings, 1,258
//!   fills, $0.000000 residual)
//! - Kalshi: witnessed $100.31 opening + 595 dated postings -> $22.6911 ($0.000000 residual) +
//!   canceled order `01a23d7e` cumulative check (`10.37` across `2` fills)
//! - Coinbase: complete 3-page USD transactions + 2 quote-sized fill commissions -> $0.16029
//!   ($0.000000 residual)
//! - IBKR: TWS v228 protobuf window frames attest orthogonal `TotalCashValue`, `AvailableFunds`,
//!   and `NetLiquidation` (`$59.00` each) and report `CashCheck::Unestablished` (zero fabricated
//!   opening balance)

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use codec::{frame_is_rolling_market_data, FRAME_KIND_HISTORY_COMPLETE};
use exact::cumulative::Cumulative;
use exact::fees::CashCheck;
use exact::num::{Mag, PosMag, Sign, Q};
use intake::Fold;
use serde_json::Value;
use tape::record::{Direction, DispatchStatus, Record, Seq};
use tape::retention::StorageClass;
use tape::store::{list_ledger_segments, list_segments, TapeConfig, TapeReader, TapeWriter};
use view::{Event, ReconciliationWindow};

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

#[test]
fn pmus_71_page_capture_reconciles_end_to_end_to_zero_residual() {
    let dir = scratch("pmus");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap = "20261205T073848Z";
    let manifest: Value =
        serde_json::from_slice(&evidence::read(&format!("{cap}/manifest.json"))).expect("json");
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
    let mut fold = Fold::declared().expect("checked-in declarations");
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
    assert_eq!(
        ledger.posting_terms.len(),
        2_432,
        "every PMUS execution principal (1258), maker fee (1014), settlement claim (154), and balance change (6) acquired a published source-bound cause"
    );
    for (id, cause) in &ledger.posting_terms {
        let occurrence = &ledger.occurrences[&cause.occurrence_id];
        let (term, source) = &ledger.published_posting_terms[&cause.term_id];
        assert!(fold.view().has_retained_source(source));
        assert!(ledger.occurrence_sources[&cause.occurrence_id]
            .iter()
            .any(|source| fold.view().has_retained_source(&source.source)));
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
    // The remaining fees have order-dependent laws. Native cumulative quantity orders every
    // prefix even when receipt pages run backwards and exchange timestamps are tied.
    assert_eq!(ledger.order_fee_inputs.len(), 244);
    let mut matched_fees = 0;
    let mut refuted_orders = std::collections::BTreeSet::new();
    let mut orders = std::collections::BTreeSet::new();
    let mut actual_fees = Q::zero();
    let mut published_fees = Q::zero();
    let mut multi_fill_control = None;
    for (id, inputs) in &ledger.order_fee_inputs {
        let application =
            match fold
                .view()
                .order_fee_application("polymarket-us", "pmus-retail", &usd, id)
            {
                Ok(application) => application,
                Err(_) => panic!("missing source-bound order fee application {id}"),
            };
        assert_eq!(application.prefix.len(), application.record_ids.len());
        assert_eq!(application.prefix.len(), application.posting_ids.len());
        assert!(application
            .sources
            .iter()
            .all(|source| fold.view().has_retained_source(source)));
        assert!(application.sources.iter().any(|source| {
            source.source.id().registry() == b"governing-document"
                && source.source.id().code() == b"pmus_changelog"
        }));
        assert!(application
            .sources
            .iter()
            .any(|source| { source.source.id().registry() == b"venue-frame" }));
        assert_eq!(application.unresolved_scope.len(), 1);
        assert_eq!(application.unresolved_scope[0].term, "order_entry");
        assert_eq!(application.empirical_prefix_agrees(), Some(true));
        assert_eq!(
            application.unresolved_scope[0].values,
            vec!["api".to_owned()]
        );
        orders.insert(inputs.order_id.clone());
        let expected = match exact::fees::eval_cumulative_cap_order_fees(
            &application.term.rate,
            application.term.rounding,
            &application.term.quantum,
            application.accumulates_per_price_level(),
            &application
                .prefix
                .iter()
                .map(|occurrence| occurrence.fill.clone())
                .collect::<Vec<_>>(),
            &application.term.full_payout,
        ) {
            exact::opt::Opt::Some { value } => value.last().expect("nonempty prefix").clone(),
            exact::opt::Opt::None => panic!("published fee evaluation"),
        };
        actual_fees = actual_fees.sub(&application.posting.amount);
        published_fees = published_fees.add(&expected);
        // None of these orders was sent by the desk, and the venue's record leaves their entry
        // channel unstated, so no published term applies: the cash posting is the venue's own
        // statement of the fee it charged and counts as stated, while the term check stays
        // conditional on the unresolved order_entry above.
        assert!(matches!(
            fold.view()
                .check_cash_posting("polymarket-us", "pmus-retail", &usd, id),
            exact::certificate::Verdict::Established { checked } if checked == application.posting.amount
        ));
        let check = application.check_amount();
        match check {
            exact::certificate::Verdict::Established { checked } => {
                assert!(checked == expected.neg());
                matched_fees += 1;
                if application.prefix.len() > 1 && expected.is_positive() {
                    multi_fill_control = Some(application);
                }
            }
            exact::certificate::Verdict::Refuted {
                kind: exact::certificate::WitnessKind::PostingTermMismatch,
                loc: exact::certificate::WitnessLoc::Index { index },
                violation,
            } => {
                assert_eq!(index + 1, application.prefix.len());
                assert!(violation == q(1, 100));
                assert!(application.posting.amount.neg() == expected.add(&q(1, 100)));
                refuted_orders.insert(application.order_id);
            }
            exact::certificate::Verdict::Refuted { .. }
            | exact::certificate::Verdict::Rejected { .. } => {
                panic!("unexpected order fee verdict for {id}")
            }
        }
    }
    // Under the declaration's own fold (buys accumulate per price level, sells take the literal
    // per-fill cap) the API schedule explains every one of the 244 charges exactly. Under the
    // literal cap alone it explained 241, and the three buys E3HJ6Z3G15P9, E3KDFGY015P1 and
    // E3Q9FS8015P6 differed by exactly one cent each.
    assert_eq!(orders.len(), 203);
    assert_eq!((matched_fees, refuted_orders.len()), (244, 0));
    assert!(actual_fees == q(3_117, 100));
    assert!(published_fees == q(3_117, 100));
    let control = multi_fill_control.expect("a positive matching native multi-fill order");
    assert_order_fee_binding_controls(fold.view(), &usd, &control);
    // All 244 have identified native causes and complete execution prefixes. None of these
    // orders was sent by the desk, so under Owen's rule (room #2399) each fee is taken as the
    // venue states it and asks for no applicable term: the native automatic/manual flag states
    // how an order was generated, not its entry channel, and the channel is not the desk's to
    // know for an order it did not send.
    let fee_ids: std::collections::BTreeSet<_> = ledger.order_fee_inputs.keys().cloned().collect();
    let obligations = fold
        .view()
        .account_conservation_obligations("polymarket-us", "pmus-retail");
    assert!(!obligations
        .iter()
        .any(|obligation| match &obligation.required {
            view::ConservationRequirement::RecordedOccurrence { posting_id }
            | view::ConservationRequirement::RetainedOccurrenceSource { posting_id }
            | view::ConservationRequirement::OrderFeePrefix { posting_id, .. } => {
                fee_ids.contains(posting_id)
            }
            view::ConservationRequirement::KeeperAttestation
            | view::ConservationRequirement::Custody
            | view::ConservationRequirement::Opening { .. }
            | view::ConservationRequirement::UnexplainedChange { .. }
            | view::ConservationRequirement::CompletePositionInventory
            | view::ConservationRequirement::OccurrenceEffectiveTime { .. }
            | view::ConservationRequirement::ApplicablePostingTerm { .. }
            | view::ConservationRequirement::RetainedDocument { .. }
            | view::ConservationRequirement::ConflictingRecords { .. } => false,
        }));
    assert_eq!(
        obligations
            .iter()
            .filter(|obligation| {
                matches!(&obligation.required,
                view::ConservationRequirement::ApplicablePostingTerm { posting_id, .. }
                    if fee_ids.contains(posting_id))
            })
            .count(),
        0,
    );
    assert!(!exact::conservation::conservation_admits(
        &fold
            .view()
            .check_account_conservation("polymarket-us", "pmus-retail")
    ));
}

fn assert_order_fee_binding_controls(
    view: &view::View,
    asset: &exact::name::Asset,
    application: &view::OrderFeeApplication,
) {
    use exact::certificate::{RejectReason, Verdict, WitnessKind};
    use exact::conservation::conservation_admits;
    assert!(!conservation_admits(&application.check()));
    assert!(conservation_admits(&application.check_amount()));
    let mut scope_hypothesis = application.clone();
    scope_hypothesis.unresolved_scope.clear();
    assert!(conservation_admits(&scope_hypothesis.check()));
    let last = application.prefix.len() - 1;
    let mut changed_charge = application.clone();
    changed_charge.prefix[last].amount = changed_charge.prefix[last].amount.sub(&q(1, 100));
    assert_eq!(changed_charge.empirical_prefix_agrees(), Some(false));
    let mut wrong = application.clone();
    wrong.prefix.remove(0);
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    let mut wrong = application.clone();
    wrong.prefix.swap(0, 1);
    assert!(!conservation_admits(&wrong.check_amount()));
    let mut wrong = application.clone();
    wrong.prefix[last].fill.qty = wrong.prefix[last].fill.qty.add(&Q::one());
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Rejected {
            reason: RejectReason::IncompleteHistory
        }
    ));
    let mut wrong = application.clone();
    wrong.prefix[0].id = wrong.prefix[last].id;
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePosting
        }
    ));
    let mut wrong = application.clone();
    wrong.prefix[last].cumulative_fee = wrong.prefix[last].cumulative_fee.add(&q(1, 100));
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Refuted {
            kind: WitnessKind::CashResidual,
            ..
        }
    ));
    // Even a self-consistent keeper total cannot turn an excessive actual fee into the law.
    let mut wrong = application.clone();
    wrong.posting.amount = wrong.posting.amount.sub(&q(1, 100));
    wrong.prefix[last].amount = wrong.posting.amount.clone();
    wrong.prefix[last].cumulative_fee = wrong.prefix[last].cumulative_fee.add(&q(1, 100));
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            ..
        }
    ));
    let mut wrong = application.clone();
    wrong.term.rate = Q::zero();
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            ..
        }
    ));
    let mut wrong = application.clone();
    wrong.prefix[last].fill.yes_price = wrong.term.full_payout.add(&Q::one());
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Rejected {
            reason: RejectReason::InvalidFeeSchedule
        }
    ));
    let mut wrong = application.clone();
    wrong.posting.term_id ^= 1;
    assert!(matches!(
        wrong.check_amount(),
        Verdict::Rejected {
            reason: RejectReason::PostingTermMissing
        }
    ));

    let id = application.posting_ids.last().expect("target posting");
    let inputs = &view
        .account("polymarket-us", "pmus-retail", asset)
        .expect("account")
        .order_fee_inputs[id];
    let declaration = &view.venue_terms()[&(
        "polymarket-us".to_owned(),
        "pmus.taker_fee_api_straight".to_owned(),
    )];
    let mut future = declaration.clone();
    future.id = "test.future_taker_rate".to_owned();
    future.effective_from = Some(view::terms::utc_from_wall_ns(2_000_000_000_000_000_000));
    let stamp = view.last_stamp().expect("receipt clock");
    let mut future_view = view.clone();
    future_view.apply(view.cut_u64(), stamp, &Event::VenueTermDeclared(future));
    let future_application =
        match future_view.order_fee_application("polymarket-us", "pmus-retail", asset, id) {
            Ok(application) => application,
            Err(_) => panic!("a future declaration cannot change historical applicability"),
        };
    assert!(future_application.unresolved_scope == application.unresolved_scope);
    assert!(conservation_admits(&future_application.check_amount()));

    let mut competing = declaration.clone();
    competing.id = "test.competing_taker_rate".to_owned();
    let mut ambiguous = view.clone();
    ambiguous.apply(view.cut_u64(), stamp, &Event::VenueTermDeclared(competing));
    assert!(matches!(
        ambiguous.order_fee_application("polymarket-us", "pmus-retail", asset, id),
        Err(RejectReason::PostingTermMissing)
    ));

    let mut unretained = declaration.clone();
    unretained.id = "test.unretained_taker_rate".to_owned();
    unretained.scope.when.push(view::TermCondition {
        term: "listing_code".to_owned(),
        values: vec![String::from_utf8_lossy(inputs.listing.id().code()).into_owned()],
    });
    unretained.provenance[0].version.digest = view::source::sha256_digest(b"unretained fee source");
    let mut unsupported = view.clone();
    unsupported.apply(view.cut_u64(), stamp, &Event::VenueTermDeclared(unretained));
    assert!(matches!(
        unsupported.order_fee_application("polymarket-us", "pmus-retail", asset, id),
        Err(RejectReason::PostingTermMissing)
    ));
}

/// The desk's own fills are held to the fee its declared terms state (ACCEPTANCE B2), on Kalshi's
/// recorded fills of one taker order (01a23b8a…: 2 then 4 contracts at 0.36, both stamped
/// 10:54:50.47166Z, charged 0.0323 and 0.0645). Kalshi's declared quadratic fee, folded by its fee
/// accumulator at the balance grid, gives exactly those charges in the order the venue sent the
/// fills; sent the other way round, each differs by 0.0001 and is refuted. Delivered in one REST
/// page, nothing states their order, and the order's total, 0.0968, is what is held.
#[test]
fn the_desks_own_kalshi_fills_are_held_to_the_declared_fee_accumulator() {
    let ticker = "KXBTCD-26DEC0306-T52899.99";
    let order = "01a23b8a-ec90-7360-a2f9-16dcfabb8dc1";
    let two = serde_json::json!({"action":"buy","count_fp":"2.00","fee_cost":"0.032300","is_taker":true,
        "market_ticker":ticker,"no_price_dollars":"0.6400","order_id":order,"side":"yes",
        "trade_id":"072ad5a1-5ae9-bdb4-19b9-9bade4ca31d8","fill_id":"072ad5a1-5ae9-bdb4-19b9-9bade4ca31d8",
        "ts":1796295290,"ts_ms":1796295290471u64,"created_time":"2026-12-03T10:54:50.47166Z",
        "yes_price_dollars":"0.3600","client_order_id":"desk-btc"});
    let four = serde_json::json!({"action":"buy","count_fp":"4.00","fee_cost":"0.064500","is_taker":true,
        "market_ticker":ticker,"no_price_dollars":"0.6400","order_id":order,"side":"yes",
        "trade_id":"072ad5a1-0b89-bc98-2c27-9f25186ece06","fill_id":"072ad5a1-0b89-bc98-2c27-9f25186ece06",
        "ts":1796295290,"ts_ms":1796295290471u64,"created_time":"2026-12-03T10:54:50.47166Z",
        "yes_price_dollars":"0.3600","client_order_id":"desk-btc"});
    let usd = codec::num::usd_asset();
    let fee = |two: &str, four: &str, deliveries: Vec<(&str, Value)>| {
        let mut fold = Fold::declared().expect("checked-in declarations");
        fold.load_default_venue_terms().expect("venue terms");
        let mut cut = 0u64;
        let mut take = |fold: &mut Fold, channel: &str, account: &str, payload: Vec<u8>| {
            cut += 1;
            let out = fold.take(&tape::record::Envelope {
                seq: Seq(cut),
                stamp: tape::clock::Stamp { wall_ns: 1_796_295_000_000_000_000 + cut, monotonic_ns: cut },
                record: Record::Frame {
                    stream_id: 11,
                    origin: "kalshi".to_owned(),
                    channel: channel.to_owned(),
                    account: account.to_owned(),
                    direction: Direction::In,
                    kind: if channel == "ws/v2" { 1 } else { 200 },
                    payload,
                },
            });
            assert!(out.decode_error.is_none(), "{channel}: {:?}", out.decode_error);
        };
        let word = tape::record::Envelope {
            seq: Seq(0),
            stamp: tape::clock::Stamp { wall_ns: 1_796_295_000_000_000_000, monotonic_ns: 0 },
            record: Record::Word {
                said: "custody".into(),
                at: "2026-12-03T00:00:00Z".into(),
                given_in: "control".into(),
                acting: vec!["kalshi".into()],
                withdrawn_bound: None,
            },
        };
        assert!(fold.take(&word).decode_error.is_none());
        take(&mut fold, "rest/series", "", serde_json::to_vec(&serde_json::json!({"series":{
            "ticker":"KXBTCD","fee_type":"quadratic","fee_multiplier":1}})).expect("json"));
        take(&mut fold, "rest/events", "", serde_json::to_vec(&serde_json::json!({"events":[{
            "event_ticker":"KXBTCD-26DEC0306","series_ticker":"KXBTCD","markets":[{"ticker":ticker,
            "event_ticker":"KXBTCD-26DEC0306","notional_value_dollars":"1.0000",
            "fractional_trading_enabled":true,"price_ranges":[{"start":"0.0000","end":"1.0000","step":"0.0100"}]}]}]}))
            .expect("json"));
        // The order is the desk's: written, sent, acknowledged under its client id, filled 6.
        let listing = exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", ticker.as_bytes()));
        let stamp = view::Stamp { wall_ns: 1_796_295_000_000_000_000, monotonic_ns: 0 };
        for event in [
            Event::OrderSubmitted {
                client_order_id: "desk-btc".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                worst_debit: Q::from_u64(3),
                worst_loss: Q::from_u64(3),
                order_intent: Some(view::OrderIntent::BuyLong),
                listing: Some(listing.clone()),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
            Event::OrderDispatched {
                client_order_id: "desk-btc".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                outcome: view::DispatchOutcome::Accepted,
            },
            Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd.clone(),
                listing: listing.clone(),
                order_id: order.to_owned(),
                client_order_id: "desk-btc".to_owned(),
                side: exact::schema::Side::Buy,
                intent: view::OrderIntent::BuyLong,
                limit: q(36, 100),
                qty: Q::from_u64(6),
                filled: Some(Q::from_u64(6)),
                terminal: true,
                status: "executed".to_owned(),
            },
        ] {
            let at = fold.view().cut_u64();
            fold.view_mut().apply(at, stamp, &event);
        }
        for (channel, payload) in deliveries {
            take(&mut fold, channel, "acct", serde_json::to_vec(&payload).expect("json"));
        }
        let posted = |id: &str| fold.view().check_cash_posting("kalshi", "acct", &usd, &format!("fill_f:{id}"));
        (posted(two), posted(four))
    };
    let ws = |fill: &Value| serde_json::json!({"type":"fill","sid":13,"msg":fill});
    let (t2, t4) = (two["trade_id"].as_str().expect("id"), four["trade_id"].as_str().expect("id"));
    let established = |verdict: &exact::certificate::Verdict<Q>, charged: Q| {
        matches!(verdict, exact::certificate::Verdict::Established { checked } if *checked == charged.neg())
    };
    // In the order the venue sent them: each fill's charge.
    let (a, b) = fee(t2, t4, vec![("ws/v2", ws(&two)), ("ws/v2", ws(&four))]);
    assert!(established(&a, q(323, 10_000)), "the 2-lot");
    assert!(established(&b, q(645, 10_000)), "the 4-lot");
    // The other way round: the declared terms give 0.0646 and 0.0322, so each is refuted.
    let (a, b) = fee(t2, t4, vec![("ws/v2", ws(&four)), ("ws/v2", ws(&two))]);
    assert!(matches!(a, exact::certificate::Verdict::Refuted { .. }), "the 2-lot sent second");
    assert!(matches!(b, exact::certificate::Verdict::Refuted { .. }), "the 4-lot sent first");
    // In one REST page: their order is unstated, and the order's total, 0.0968, is held.
    let page = serde_json::json!({"fills":[four.clone(), two.clone()],"cursor":""});
    let (a, b) = fee(t2, t4, vec![("rest/fills", page)]);
    assert!(established(&a, q(323, 10_000)) && established(&b, q(645, 10_000)));
}

#[test]
fn kalshi_capture_reconciles_end_to_end_with_witnessed_opening_and_canceled_order() {
    let dir = scratch("kalshi");
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    let cap_0700 = "20261205T0700Z";
    let cap_0738 = "20261205T073848Z";

    for (base, files) in [
        (
            &cap_0738,
            vec![
                ("kalshi/portfolio_balance.json", "rest/balance"),
                ("kalshi/portfolio_deposits.json", "rest/deposits"),
            ],
        ),
        (
            &cap_0700,
            vec![
                ("kalshi/portfolio_fills_p1.json", "rest/fills"),
                ("kalshi/portfolio_fills_p2.json", "rest/fills"),
                ("kalshi/portfolio_settlements_p1.json", "rest/settlements"),
                (
                    "kalshi/order_01a23d7e-e0d8-7025-a35a-7ed277960096.json",
                    "rest/order",
                ),
            ],
        ),
    ] {
        for (rel, channel) in files {
            let payload = evidence::read(&format!("{base}/{rel}"));
            writer
                .append(Record::Frame {
                    stream_id: 1,
                    origin: "kalshi".to_owned(),
                    channel: channel.to_owned(),
                    account: "kalshi-member".to_owned(),
                    direction: Direction::In,
                    kind: 0,
                    payload,
                })
                .expect("append");
        }
    }
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("load venue terms");
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    // Before witnessed opening is supplied, reconciliation MUST report Unestablished (never 0).
    let ledger_before = fold
        .view()
        .account("kalshi", "kalshi-member", &usd)
        .expect("kalshi ledger");
    assert!(matches!(
        ledger_before.reconcile(),
        CashCheck::Unestablished { .. }
    ));

    // Apply witnessed opening ($100.31 at 2026-12-03T09:56:26Z) across all three balance-affecting
    // Kalshi streams (fills, settlements, deposits); completing only fills must stay Unestablished!
    let cutoff = codec::num::parse_rfc3339("kalshi", "2026-12-03T09:56:26Z").expect("cutoff");
    let required = vec![
        "rest/fills".to_owned(),
        "rest/settlements".to_owned(),
        "rest/deposits".to_owned(),
    ];
    let window = ReconciliationWindow::FromWitnessedOpening {
        opening: q(10_031, 100),
        effective_from: Some(cutoff),
    };
    let cut = fold.view().cut_u64();
    let stamp = fold.view().last_stamp().expect("stamp");
    fold.view_mut().apply(
        cut,
        stamp,
        &Event::HistoryWindow {
            origin: "kalshi".to_owned(),
            account: "kalshi-member".to_owned(),
            asset: usd.clone(),
            stream: "rest/fills".to_owned(),
            required_streams: required.clone(),
            window: window.clone(),
        },
    );
    assert!(matches!(
        fold.view()
            .account("kalshi", "kalshi-member", &usd)
            .expect("kalshi ledger")
            .reconcile(),
        CashCheck::Unestablished { .. }
    ));
    for stream in ["rest/settlements", "rest/deposits"] {
        let c = fold.view().cut_u64();
        fold.view_mut().apply(
            c,
            stamp,
            &Event::HistoryWindow {
                origin: "kalshi".to_owned(),
                account: "kalshi-member".to_owned(),
                asset: usd.clone(),
                stream: stream.to_owned(),
                required_streams: required.clone(),
                window: window.clone(),
            },
        );
    }

    let ledger = fold
        .view()
        .account("kalshi", "kalshi-member", &usd)
        .expect("kalshi ledger");
    assert!(ledger.conflicts.is_empty());
    match ledger.reconcile() {
        CashCheck::Reconciled { balance, postings } => {
            assert_eq!(postings, 595);
            assert!(balance == q(226_911, 10_000), "expected $22.6911");
        }
        other @ (CashCheck::Unestablished { .. } | CashCheck::Residual { .. }) => {
            panic!(
                "Kalshi did not reconcile cleanly: {}",
                describe_check(&other)
            )
        }
    }
    assert!(
        ledger.check_order_cumulative("01a23d7e-e0d8-7025-a35a-7ed277960096")
            == Some(Cumulative::Agrees {
                filled: q(1_037, 100),
                fills: 2
            })
    );
    assert!(
        ledger.posting_terms.len() >= 380,
        "Kalshi fills, 89/89 settlements, 89/89 pair redemptions, and deposits must acquire source-bound causes (got {})",
        ledger.posting_terms.len()
    );
    for (id, cause) in &ledger.posting_terms {
        let occurrence = &ledger.occurrences[&cause.occurrence_id];
        let (term, source) = &ledger.published_posting_terms[&cause.term_id];
        assert!(fold.view().has_retained_source(source));
        assert!(ledger.occurrence_sources[&cause.occurrence_id]
            .iter()
            .any(|s| fold.view().has_retained_source(&s.source)));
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
        assert!(matches!(
            exact::conservation::check_posting_term(&wrong, occurrence, term),
            exact::certificate::Verdict::Refuted { .. }
        ));
    }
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
    let mut fold = Fold::declared().expect("checked-in declarations");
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
    assert_eq!(
        ledger.posting_terms.len(),
        21,
        "all 21 completed Coinbase USD transactions must acquire published source-bound causes"
    );
    for (id, cause) in &ledger.posting_terms {
        let occurrence = &ledger.occurrences[&cause.occurrence_id];
        let (term, source) = &ledger.published_posting_terms[&cause.term_id];
        assert!(fold.view().has_retained_source(source));
        assert!(ledger.occurrence_sources[&cause.occurrence_id]
            .iter()
            .any(|s| fold.view().has_retained_source(&s.source)));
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
        assert!(matches!(
            exact::conservation::check_posting_term(&wrong, occurrence, term),
            exact::certificate::Verdict::Refuted { .. }
        ));
    }
    assert_eq!(ledger.physical_fills.len(), 2);
    assert_eq!(ledger.wallet_legs.len(), 2);
    assert!(fold
        .view()
        .account_positions("coinbase", "cb-retail")
        .is_none_or(|positions| positions.positions.is_empty()));
    assert!(
        fold.view().physical_delivery(ledger).is_err(),
        "USD legs alone cannot prove receipt in the USDT wallet"
    );
    assert!(!exact::conservation::conservation_admits(
        &fold
            .view()
            .check_account_conservation("coinbase", "cb-retail")
    ));
}

#[path="accounts/keeper.rs"]
mod keeper;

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
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("load venue terms");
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
            acting: vec!["kalshi".to_owned()],
            withdrawn_bound: None,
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
            manifest_blob: None,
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
            manifest_blob: None,
        })
        .expect("leaked forecast");
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("load venue terms");
    while let Some(env) = reader.read_next().expect("read") {
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "error: {:?}", out.decode_error);
    }
    let _ = fs::remove_dir_all(&dir);

    let usd = codec::num::usd_asset();
    // The exact 30 USD reserve survived replay and the uncertain write.
    let held = fold
        .view()
        .open_reserves()
        .values()
        .filter(|r| r.origin == "kalshi" && r.asset == usd)
        .fold(Q::zero(), |sum, r| sum.add(&r.worst_debit));
    assert!(held == Q::from_u64(30));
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

    let mut live_fold = Fold::declared().expect("checked-in declarations");
    live_fold
        .load_default_venue_terms()
        .expect("load venue terms for live fold");

    // The live fold is the one publisher. A follower is another process: it holds a world state
    // of its own, never sees a frame, and takes each step as bytes from the shared ring. Both
    // begin from the same declared venue terms.
    let begun = live_fold.view().clone();
    let mut publisher = intake::bus::Publisher::new(live_fold);
    let ring = scratch("live-vs-replay-ring");
    publisher.ring(&ring, 64 << 20, 1, 0).expect("create the ring");
    let mut follower =
        intake::bus::Follower::attach(&ring, intake::bus::Replica::of(begun, None, 0)).expect("attach");
    let mut followed = Vec::new();

    let mut feed_live = |rec: Record| {
        let env = writer.append(rec).expect("append");
        let published = publisher.take(&env).expect("fold and publish");
        let step = &published.step;
        assert!(
            step.decode_error.is_none(),
            "live decode error seq={}: {:?}",
            env.seq.0,
            step.decode_error
        );
        assert_eq!(step.cut(), env.seq.0);
        assert!(
            !step.transition.ops.is_empty(),
            "a receipt at least advances the cut"
        );
        match follower.poll() {
            Ok(intake::bus::Followed::Step(applied)) => {
                let intake::bus::Applied {
                    receipt,
                    outcome: out,
                    chain,
                } = *applied;
                assert!(
                    out.transition == step.transition,
                    "the transition at seq {} did not come back equal from the ring",
                    env.seq.0
                );
                // The follower is told what the record was and which input it has now seen.
                assert_eq!(receipt, intake::bus::Receipt::of(&env.record));
                assert_eq!(chain, published.chain);
                followed.push((out.cut, out.events));
            }
            Ok(intake::bus::Followed::Level) => panic!("step {} was not on the ring", env.seq.0),
            Ok(intake::bus::Followed::Gap { from, to }) => panic!("gap {from}..{to}"),
            Err(stopped) => panic!("follower stopped at seq {}: {stopped:?}", env.seq.0),
        }
        assert!(matches!(follower.poll(), Ok(intake::bus::Followed::Level)));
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
        acting: vec![
            "kalshi".to_owned(),
            "polymarket-us".to_owned(),
            "coinbase".to_owned(),
            "ibkr".to_owned(),
        ],
        withdrawn_bound: None,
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
    let live_cut = publisher.view().cut_u64();
    writer.close("sealed").expect("close");
    let _ = fs::remove_file(&ring);

    // Fresh cold replay from the sealed zstd tape up to the exact same cut (`live_cut`), plus
    // verifying trailing `Record::Stopped` leaves every domain state coordinate unchanged!
    let mut replay_fold = Fold::declared().expect("checked-in declarations");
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
        // What the follower was handed for this receipt is what a fold that decodes it returns.
        if let Some((_, events)) = followed.iter().find(|(cut, _)| *cut == env.seq.0) {
            assert!(
                *events == out.events,
                "the follower's events at seq {} differ from a decoding fold's",
                env.seq.0
            );
        }
    }
    // Decoding ahead of the fold changes nothing it publishes: the same tape through a fold that
    // decodes every frame itself, through one that takes the decoders' work, and through one
    // that takes every reading from the session it handed to a stage ahead of it, publishes the
    // same transition and the same chain at every step.
    {
        let declared = || {
            let mut fold = Fold::declared().expect("checked-in declarations");
            fold.load_default_venue_terms().expect("venue terms");
            fold
        };
        let mut plain = intake::bus::Publisher::new(declared());
        let mut ahead = intake::bus::Publisher::new(declared());
        let mut staged = intake::bus::Publisher::new(declared());
        let mut session = staged.take_session();
        let pool = intake::predecode::Pool::new().expect("decoders");
        let mut reader = TapeReader::open(&dir).expect("open reader");
        let mut window = std::collections::VecDeque::new();
        let mut decoded_ahead = 0usize;
        let mut sessioned = 0usize;
        loop {
            while window.len() < pool.width() {
                let Some(env) = reader.read_next().expect("read_next") else {
                    break;
                };
                let env = std::sync::Arc::new(env);
                let pending = pool.submit(std::sync::Arc::clone(&env), ahead.codecs());
                let for_session = pool.submit(std::sync::Arc::clone(&env), session.codecs());
                window.push_back((env, pending, for_session));
            }
            let Some((env, pending, for_session)) = window.pop_front() else {
                break;
            };
            let made = pending.wait();
            decoded_ahead += usize::from(made.is_some());
            let taken_ahead = ahead.take_predecoded(&env, made).expect("publish ahead");
            let read = session.take(&env, false, for_session.wait());
            let taken_staged = staged.take_sessioned(&env, read).expect("publish staged");
            sessioned += 1;
            let taken_plain = plain.take(&env).expect("publish plain");
            assert!(
                taken_ahead.step.transition == taken_plain.step.transition,
                "the transition at seq {} differs when its frame was decoded ahead",
                env.seq.0
            );
            assert!(
                taken_staged.step.transition == taken_plain.step.transition,
                "the transition at seq {} differs when the session read it ahead of the fold",
                env.seq.0
            );
            assert_eq!(taken_ahead.chain, taken_plain.chain);
            assert_eq!(taken_staged.chain, taken_plain.chain);
        }
        assert!(decoded_ahead > 0, "no frame was decoded ahead of the fold");
        assert!(sessioned > 0, "no receipt was read by a handed-over session");
        assert_eq!(ahead.chain(), plain.chain());
        assert_eq!(staged.chain(), plain.chain());
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(saw_stopped, "tape must seal with Record::Stopped");

    let lv = publisher.view();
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

    // The follower equals the live fold at the same cut, coordinate for coordinate.
    let fv = follower.view();
    assert!(!followed.is_empty());
    assert_eq!(fv.cut_u64(), lv.cut_u64());
    assert_eq!(fv.accounts().len(), lv.accounts().len());
    for (k, la) in lv.accounts() {
        let fa = fv.accounts().get(k).expect("matching follower account");
        assert!(la.attested_available == fa.attested_available);
        assert!(la.attested_total_cash == fa.attested_total_cash);
        assert!(la.attested_net_liquidation == fa.attested_net_liquidation);
        assert_eq!(la.postings.len(), fa.postings.len());
        assert_eq!(la.fills.len(), fa.fills.len());
        assert_eq!(la.orders.len(), fa.orders.len());
        assert!(la.reconcile() == fa.reconcile());
    }
    assert_eq!(fv.open_reserves().len(), lv.open_reserves().len());
    assert_eq!(fv.listings().len(), lv.listings().len());
    assert_eq!(fv.forecasts().len(), lv.forecasts().len());
    assert!(fv.word().is_some() == lv.word().is_some());
}

/// Move 1 Commit 1 real-data acceptance test:
/// Proves that the same retained real 4-venue history produces the exact same account state,
/// reconciled balances (`$0.000000` residual), cumulative order/fill state, outstanding custody
/// exposure, authorization (`Word`) usage, applicable provenance (listings/series/determinations),
/// and pinned evidence in exact `Seq` order before and after:
/// 1. Rolling market-data pruning on archive receipts,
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
        rolling_segment_bytes: None,
        compact_rolling: false,
        blob_dir: None,
    };

    let mut live_fold = Fold::declared().expect("checked-in declarations");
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
            } if frame_is_rolling_market_data(&codec::declared().expect("checked-in declarations"), origin, channel, account, *kind, payload) => {
                StorageClass::Rolling
            }
            Record::Began { .. }
            | Record::Stopped { .. }
            | Record::Word { .. }
            | Record::OrderIntent { .. }
            | Record::OrderOutcome { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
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
                acting: vec![
                    "kalshi".to_owned(),
                    "polymarket-us".to_owned(),
                    "coinbase".to_owned(),
                    "ibkr".to_owned(),
                ],
                withdrawn_bound: None,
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
                    manifest_blob: None,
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

        // Archive the closed rolling segments and prune them on their receipts, while the
        // permanent ledger stays intact!
        assert!(writer.archive_closed_to(&arch).expect("archive").contains(&0));
        assert!(writer
            .prune_archived(writer.next_seq())
            .expect("prune")
            .contains(&0));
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

    // Snapshot the Run 1 live pinned book before Run 2's `Record::Began` retires pre-restart sockets.
    let pinned_ag =
        exact::name::Agreement::of(exact::name::Scoped::of(b"kalshi market", b"KXBTC-PINNED"));
    let live_book_run1 = live_fold
        .view()
        .book("kalshi", &pinned_ag)
        .expect("live View must hold pinned rolling L2 book during Run 1")
        .clone();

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
    let mut local_fold = Fold::declared().expect("checked-in declarations");
    local_fold
        .load_default_venue_terms()
        .expect("load venue terms");
    let mut local_reader = TapeReader::open(&dir).expect("open local reader");
    let mut saw_pinned_at_exact_seq = false;
    let mut replay_book_run1: Option<view::Book> = None;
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
        if env.seq == pinned_book_seq {
            replay_book_run1 = local_fold.view().book("kalshi", &pinned_ag).cloned();
        }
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
    // Pinned rolling L2 book from Run 1 MUST replay identically at its exact Run 1 cut (even after
    // seg_0 pruning), AND MUST be retired once Run 2 emits `Record::Began` so abandoned pre-restart
    // socket depth never masquerades as live executable liquidity across a restart!
    let replay_book_run1 = replay_book_run1.expect(
        "pinned rolling L2 book must replay identically at its Run 1 cut after seg_0 pruning",
    );
    assert_eq!(live_book_run1.cut, pinned_book_seq.0);
    assert_eq!(replay_book_run1.cut, pinned_book_seq.0);
    assert_eq!(live_book_run1.bids.len(), replay_book_run1.bids.len());
    assert_eq!(live_book_run1.asks.len(), replay_book_run1.asks.len());
    assert!(
        lv.book("kalshi", &pinned_ag).is_none(),
        "live View must retire abandoned Run 1 socket book upon Run 2 Record::Began"
    );
    assert!(
        rv.book("kalshi", &pinned_ag).is_none(),
        "replayed View must retire abandoned Run 1 socket book upon Run 2 Record::Began"
    );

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
    fn make_depth_frame(req_id: i32, op: u64, side: i32, price: f64, size: &str) -> Vec<u8> {
        let mut inner = Vec::new();
        // field 1: position (varint)
        encode_varint(&mut inner, 1 << 3);
        encode_varint(&mut inner, 0);
        // field 2: 0 inserts a new row, 1 replaces an existing row.
        encode_varint(&mut inner, 2 << 3);
        encode_varint(&mut inner, op);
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
    let depth_no_bid = make_depth_frame(502, 0, 1, 0.40, "300");
    let update_no_bid = make_depth_frame(502, 1, 1, 0.40, "500");
    let depth_yes_ask = make_depth_frame(501, 0, 0, 0.60, "500");
    let depth_yes_bid = make_depth_frame(501, 0, 1, 0.58, "250");

    let run_fold = |with_terms: bool| -> Fold {
        let mut fold = Fold::declared().expect("checked-in declarations");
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
            // Replace the NO row after YES arrives; do not add a second 500-lot row.
            (Direction::In, update_no_bid.clone()),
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
    assert_eq!(mirror.term.provenance[0].version.source.id().code(), b"forecastex_rulebook_pdf");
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

    // Defect #3 regression: retiring `X_NO`'s book leaves no projected key behind and does not
    // corrupt `X_YES`'s native observation history. A halt is read where it is asked and
    // removes no book; the book leaves when its feed stops carrying it.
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
        licensed_fold.view().book("ibkr", &no_ag).is_some(),
        "a halt removes no book"
    );
    assert!(licensed_fold
        .view()
        .lifecycle("ibkr", &no_ag)
        .is_some_and(|record| record.kind == view::LifecycleKind::Halted));
    licensed_fold.view_mut().retire_subscription(
        "ibkr",
        9,
        &no_ag,
        exact::schema::BookExtent::Full,
    );
    assert!(
        licensed_fold.view().book("ibkr", &no_ag).is_none(),
        "the feed's retirement of X_NO removes X_NO's book"
    );
    let yes_after = licensed_fold
        .view()
        .book("ibkr", &yes_ag)
        .expect("X_YES's own native observation stream remains intact");
    assert!(yes_after.records == vec![exact::num::Mag::from_u64(4), exact::num::Mag::from_u64(5)]);
    assert!(yes_after.asks.len() == 1 && yes_after.asks[0].qty == Q::from_u64(500));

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
            (Direction::In, update_no_bid),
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
        writer.flush().expect("flush live session tape");
    }
    let mut reader = tape::store::TapeReader::open(&dir).expect("reopen tape");
    let mut replay_fold = Fold::declared().expect("checked-in declarations");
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
    let no = replay_fold.view().book("ibkr", &no_ag).expect("NO replay");
    let yes = replay_fold.view().book("ibkr", &yes_ag).expect("YES replay");
    assert_eq!((no.bids.len(), yes.asks.len()), (1, 1));
    assert!(no.bids[0].price == p04 && no.bids[0].qty == Q::from_u64(500));
    assert!(yes.asks[0].price == p06 && yes.asks[0].qty == Q::from_u64(500));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn order_intent_projects_four_way_intent_wire_digest_and_governing_term_sources_into_reserve() {
    let dir = scratch("reserve-provenance");
    let sources_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let mut seed_view = view::View::new();
    let zero_stamp = view::Stamp {
        wall_ns: 1_796_880_000_000_000_000,
        monotonic_ns: 1,
    };
    let mut term_events =
        codec::terms::load_venue_terms_dir(&sources_dir).expect("load venue terms");
    let archived = codec::accounting::archived_documents(&sources_dir, &term_events)
        .expect("every cited document is archived");
    term_events.extend(archived);
    for ev in &term_events {
        seed_view.apply(0, zero_stamp, ev);
    }
    let pmus_market = br#"{"markets":[{"slug":"pm-prov-1","description":"Test market","minimumTradeQty":0.01,"orderPriceMinTickSize":0.01,"bestBidQuote":{"value":"0.40","currency":"USD"}}]}"#;
    let mkt_evs = codec::declared_frame("polymarket-us", "rest/markets", "", 1, pmus_market)
        .expect("decode market");
    for ev in &mkt_evs {
        seed_view.apply(1, zero_stamp, ev);
    }
    let at = view::terms::utc_from_wall_ns(zero_stamp.wall_ns);
    let outbound = codec::order_wire::OutboundOrderIntent {
        origin: "polymarket-us".to_owned(),
        account: "pmus-acct".to_owned(),
        client_order_id: "cid-buy-short-prov".to_owned(),
        listing_code: "pm-prov-1".to_owned(),
        intent: view::OrderIntent::BuyShort,
        qty: q(3, 1),
        limit_price: q(40, 100),
        worst_debit: q(190, 100),
        worst_loss: q(190, 100),
        time_in_force: codec::order_wire::TimeInForce::ImmediateOrCancel,
        post_only: false,
        deadline_monotonic_ns: 9_999_999,
    };
    let payload = codec::order_wire::encode_order_submission(&seed_view, &outbound, &at)
        .expect("encode BUY_SHORT order");
    // The WAL carries the identity in Record::OrderIntent and retains only
    // the native method, target and body inside the request.
    let wire: Value = serde_json::from_slice(&payload).unwrap();
    let payload = serde_json::to_vec(&serde_json::json!({
        "method": wire["method"], "target": wire["target"], "body": wire["body"]
    }))
    .unwrap();
    let expected_digest = view::source::sha256_digest(&payload);
    let expected_len = u64::try_from(payload.len()).expect("len fits u64");

    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("open");
    writer
        .append(Record::Began {
            run_id: 17,
            monotonic_clock: "test".into(),
            binary_sha256: [1; 32],
        })
        .unwrap();
    writer
        .append(Record::Frame {
            stream_id: 1,
            origin: "polymarket-us".to_owned(),
            channel: "rest/markets".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: pmus_market.to_vec(),
        })
        .expect("append market");
    let intent_seq = writer.next_seq().0;
    writer
        .append_durable(Record::OrderIntent {
            client_order_id: outbound.client_order_id.clone(),
            origin: outbound.origin.clone(),
            account: outbound.account.clone(),
            asset: "USD".to_owned(),
            worst_debit: "1.90".to_owned(),
            worst_loss: "1.90".to_owned(),
            deadline_monotonic_ns: outbound.deadline_monotonic_ns,
            payload: payload.clone(),
        })
        .expect("append durable intent");
    writer
        .append_durable(Record::OrderOutcome {
            client_order_id: outbound.client_order_id.clone(),
            origin: outbound.origin.clone(),
            account: outbound.account.clone(),
            status: DispatchStatus::Accepted,
            detail: String::new(),
        })
        .unwrap();
    let reply = |run_id, id: &str| {
        intake::entry::Reply {
            origin: outbound.origin.clone(),
            run_id,
            intent_seq,
            client: outbound.client_order_id.clone(),
            body: serde_json::to_vec(&serde_json::json!({"id":id,"executions":[]})).unwrap(),
        }
        .frame(&outbound.account, 200)
        .unwrap()
    };
    writer.append_durable(reply(16, "native-order")).unwrap();
    for _ in 0..2 {
        writer.append_durable(reply(17, "native-order")).unwrap();
    }
    // A second order on the same body, this one linked to the decision that produced it.
    let linked = serde_json::to_vec(&serde_json::json!({
        "method": wire["method"], "target": wire["target"], "body": wire["body"],
        "decision": {"menu": vec![7u8; 32], "alternative": 2, "chain": vec![9u8; 32], "cut": 4}
    }))
    .unwrap();
    writer
        .append_durable(Record::OrderIntent {
            client_order_id: "cid-linked".to_owned(),
            origin: outbound.origin.clone(),
            account: outbound.account.clone(),
            asset: "USD".to_owned(),
            worst_debit: "1.90".to_owned(),
            worst_loss: "1.90".to_owned(),
            deadline_monotonic_ns: outbound.deadline_monotonic_ns,
            payload: linked,
        })
        .expect("append linked intent");
    writer.close("done").expect("close");

    let mut reader = TapeReader::open(&dir).expect("reader");
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("load terms");
    // The straight maker and taker citations usually share a document.
    // Bind the same Tier 1 row in the later archive to the maker alone,
    // so the WAL's retained documents distinguish the two roles.
    let term =
        |id: &str| seed_view.venue_terms()[&("polymarket-us".to_owned(), id.to_owned())].clone();
    let mut maker = term("pmus.maker_fee_straight_tier1");
    let mut citation = term("pmus.maker_fee_combo").provenance[0].clone();
    citation.through = maker.provenance[0].through.clone();
    citation.from = citation.through.clone();
    let bytes = fs::read_to_string(sources_dir.join("../evidence").join(&citation.file)).unwrap();
    assert_eq!(bytes.lines().filter(|row| *row == citation.through).count(), 1);
    let maker_source = fold
        .view()
        .term_publication(&citation)
        .unwrap()
        .version
        .clone();
    maker.provenance = vec![citation];
    fold.view_mut()
        .apply(0, zero_stamp, &view::Event::VenueTermDeclared(maker));
    let mut replies = 0;
    let mut entered = Vec::new();
    while let Some(env) = reader.read_next().expect("read") {
        if matches!(&env.record, Record::Frame {channel,..} if channel == intake::entry::CHANNEL) {
            replies += 1;
            if replies == 1 {
                assert!(fold.take(&env).decode_error.is_some());
                continue;
            }
        }
        let out = fold.take(&env);
        assert!(out.decode_error.is_none(), "err: {:?}", out.decode_error);
        for op in &out.transition.ops {
            if matches!(op, view::Op::OrderEntered { .. }) {
                entered.push((env.seq.0, op.clone()));
            }
        }
    }
    assert_eq!(replies, 3);
    let _ = fs::remove_dir_all(&dir);

    // Each order reaches a follower as it was written to the WAL, at the intent's own cut and
    // before any reply: what the wire body states, and the decision it cites when it cites one.
    let [(first_seq, view::Op::OrderEntered {
        key,
        listing,
        intent,
        immediate,
        post_only,
        limit,
        quantity,
        decision,
        ..
    }), (_, view::Op::OrderEntered {
        key: linked_key,
        decision: linked_decision,
        ..
    })] = entered.as_slice()
    else {
        panic!("two entered orders, got {}", entered.len());
    };
    assert_eq!(*first_seq, intent_seq);
    assert_eq!(key.2, "cid-buy-short-prov");
    assert_eq!(listing.as_ref().map(|a| a.id().code()), Some(b"pm-prov-1".as_slice()));
    assert_eq!(*intent, view::OrderIntent::BuyShort);
    assert!(*immediate && !*post_only);
    assert!(*quantity == q(3, 1));
    assert!(*limit == q(40, 100));
    assert!(decision.is_none());
    assert_eq!(linked_key.2, "cid-linked");
    assert!(
        *linked_decision
            == Some(view::DecisionRef {
                menu: [7; 32],
                alternative: 2,
                chain: [9; 32],
                cut: 4,
            })
    );

    let rkey = (
        "polymarket-us".to_owned(),
        "pmus-acct".to_owned(),
        "cid-buy-short-prov".to_owned(),
    );
    let reserve = fold
        .view()
        .open_reserves()
        .get(&rkey)
        .expect("reserve recorded");
    assert_eq!(reserve.order_intent, Some(view::OrderIntent::BuyShort));
    assert_eq!(
        reserve.listing.as_ref().map(|a| a.id().code()),
        Some(b"pm-prov-1".as_slice())
    );
    assert!(reserve.body_sha256.as_ref() == Some(&expected_digest));
    assert_eq!(reserve.body_bytes, expected_len);
    let terms = fold
        .view()
        .resolve_venue_terms(
            &outbound.origin,
            &outbound.account,
            &outbound.listing_code,
            None,
            &[("order_entry".into(), "api".into())],
            &at,
        )
        .unwrap();
    let sources = |immediate| {
        let ids = terms.reachable_term_ids(immediate, false).unwrap();
        fold.view()
            .governing_sources_for_terms(&outbound.origin, &ids)
    };
    assert!(sources(false).contains(&maker_source));
    assert!(!reserve.governing_term_sources.contains(&maker_source));
    assert!(reserve.governing_term_sources == sources(true));
    assert!(
        !reserve.governing_term_sources.is_empty(),
        "reserve must carry retained governing term revisions active at submission"
    );
    for source in &reserve.governing_term_sources {
        assert!(
            fold.view().has_retained_source(source),
            "every reserve governing term source must be retained in View"
        );
    }
}

#[test]
fn private_documentary_evidence_isolated_from_governing_lineages_and_pmus_price_range_close_distinct(
) {
    let mut fold = Fold::declared().expect("checked-in declarations");
    fold.load_default_venue_terms().expect("load terms");
    let governing_before: Vec<_> = fold.view().source_lineages().keys().cloned().collect();

    // 1. Fold real private balance frame (`retain_native_sources`) + standalone `history/request`
    //    frame (`intake::history::document`, emitted WITHOUT AccountEvidence!).
    let bal_env = tape::record::Envelope {
        seq: Seq(0),
        stamp: tape::clock::Stamp {
            wall_ns: 1_765_000_000_000_000_000,
            monotonic_ns: 1,
        },
        record: Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: "rest/balance".to_owned(),
            account: "acct-priv".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: br#"{"balance":2269,"portfolio_value":0}"#.to_vec(),
        },
    };
    let out_bal = fold.take(&bal_env);
    assert!(out_bal.decode_error.is_none());

    let hist_req_env = tape::record::Envelope {
        seq: Seq(1),
        stamp: tape::clock::Stamp {
            wall_ns: 1_765_000_001_000_000_000,
            monotonic_ns: 2,
        },
        record: Record::Frame {
            stream_id: 2,
            origin: "capture".to_owned(),
            channel: "history/request".to_owned(),
            account: "acct-priv".to_owned(),
            direction: Direction::Out,
            kind: 0,
            payload: br#"{"schema":1,"origin":"polymarket-us","channel":"rest/activities","base_path":"/v1/portfolio/activities","target":"/v1/portfolio/activities?limit=100","walk_id":"walk-priv-1","cursor_param":"cursor","page":1,"limit":100,"cursor":null}"#.to_vec(),
        },
    };
    let out_req = fold.take(&hist_req_env);
    assert!(
        out_req.decode_error.is_none(),
        "err: {:?}",
        out_req.decode_error
    );

    // Public `source_lineages()` MUST remain strictly identical (ZERO private venue-frame or
    // history-request sources leaked into public governing lineages!).
    let governing_after: Vec<_> = fold.view().source_lineages().keys().cloned().collect();
    assert_eq!(
        governing_before, governing_after,
        "private balance & standalone history/request frames must NEVER enter View::source_lineages()"
    );
    assert!(
        fold.view().account_evidence_lineages().len() >= 2,
        "both private balance frame and standalone history/request must populate account_evidence_lineages()"
    );

    // The retained asset-price trading rule names the settlement instant.
    // The instrument expires two weeks after trading ends.
    let fixture_bytes =
        fs::read(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
            "../../rows/evidence/fixtures/polymarket-us/catalog/rest_events_price_range.json",
        ))
        .expect("read PMUS price_range fixture");
    let fixture_json: serde_json::Value =
        serde_json::from_slice(&fixture_bytes).expect("parse fixture json");
    let payload_bytes = serde_json::to_vec(&fixture_json["payload"]).expect("serialize payload");
    let pmus_env = tape::record::Envelope {
        seq: Seq(2),
        stamp: tape::clock::Stamp {
            wall_ns: 1_765_000_002_000_000_000,
            monotonic_ns: 3,
        },
        record: Record::Frame {
            stream_id: 3,
            origin: "polymarket-us".to_owned(),
            channel: "rest/events_open".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: payload_bytes,
        },
    };
    let out_pmus = fold.take(&pmus_env);
    assert!(
        out_pmus.decode_error.is_none(),
        "err: {:?}",
        out_pmus.decode_error
    );
    let mkt = exact::name::Agreement::of(exact::name::Scoped::of(
        b"polymarket-us market",
        b"cpc-btc-pricerange-yr-12-31-2026-47500",
    ));
    let win_end = fold
        .view()
        .declared_settlement_window_end(&mkt)
        .expect("windowEnd preserved as declared_settlement_window_end");
    let expected_win_end = codec::num::parse_rfc3339("polymarket-us", "2027-01-01T05:00:00Z")
        .expect("parse Jan 1 05:00Z");
    assert!(win_end.ticks_ns() == expected_win_end.ticks_ns());
    assert!(matches!(
        fold.view().scheduled_trading_close(&mkt),
        view::ScheduledTradingClose::Declared(close) if close.ticks_ns() == expected_win_end.ticks_ns()
    ));

    // 3. Real live IBKR Flex XML (`fromDate="20260101" <= dateOpened="20261204"`,
    //    empty `<OpenPositions>`, `$10 + $49 = $59.00` deposits) proves `CompleteFromGenesis`,
    //    compiles `ibkr.flex_cash_posting` through `exact::conservation::check_posting_term`,
    //    and refutes +$0.01 tampering.
    let flex_xml = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U30490765" fromDate="20260101" toDate="20261210" period="YearToDate" whenGenerated="20261211;233704"><AccountInformation dateOpened="20261204" /><OpenPositions></OpenPositions><Trades></Trades><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" description="ADJUSTMENT: PROMOTION" symbol="" amount="10" currency="USD" accountId="U30490765" transactionID="44698300649" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" description="CASH RECEIPTS / ELECTRONIC FUND TRANSFERS" symbol="" amount="49" currency="USD" accountId="U30490765" transactionID="44700162376" /></CashTransactions><InterestAccruals></InterestAccruals><Transfers></Transfers></FlexStatement></FlexStatements></FlexQueryResponse>"#;
    let flex_env = tape::record::Envelope {
        seq: Seq(3),
        stamp: tape::clock::Stamp {
            wall_ns: 1_765_000_003_000_000_000,
            monotonic_ns: 4,
        },
        record: Record::Frame {
            stream_id: 4,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: "U30490765".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: flex_xml.to_vec(),
        },
    };
    let out_flex = fold.take(&flex_env);
    assert!(
        out_flex.decode_error.is_none(),
        "err: {:?}",
        out_flex.decode_error
    );
    let ibkr_ledger = fold
        .view()
        .account("ibkr", "U30490765", &codec::num::usd_asset())
        .expect("ibkr ledger");
    assert!(ibkr_ledger.window_complete());
    assert!(matches!(
        ibkr_ledger.window,
        view::ReconciliationWindow::CompleteFromGenesis
    ));
    let ibkr_pos = fold
        .view()
        .account_positions("ibkr", "U30490765")
        .expect("ibkr empty position inventory");
    assert!(ibkr_pos.inventory.as_ref().is_some_and(|m| m.is_empty()));
    assert_eq!(ibkr_ledger.posting_terms.len(), 2);
    for (id, cause) in &ibkr_ledger.posting_terms {
        let occ = &ibkr_ledger.occurrences[&cause.occurrence_id];
        let (term, src) = &ibkr_ledger.published_posting_terms[&cause.term_id];
        assert!(fold.view().has_retained_source(src));
        let p = exact::conservation::TermPosting {
            occurrence_id: cause.occurrence_id,
            term_id: cause.term_id,
            amount: ibkr_ledger.postings[id].amount.clone(),
        };
        assert!(matches!(
            exact::conservation::check_posting_term(&p, occ, term),
            exact::certificate::Verdict::Established { .. }
        ));
        let wrong = exact::conservation::TermPosting {
            amount: p.amount.add(&q(1, 100)),
            ..p
        };
        assert!(matches!(
            exact::conservation::check_posting_term(&wrong, occ, term),
            exact::certificate::Verdict::Refuted { .. }
        ));
    }
}

#[test]
fn session_environment_stream_book_retirement_and_flex_cash_report_controls() {
    use exact::name::{Agreement, Scoped};
    use exact::schema::ParamValue;
    use tape::record::Envelope;

    let mut fold = Fold::declared().expect("checked-in declarations");
    let st = |n: u64| tape::clock::Stamp {
        // 2026-12-12 UTC (strictly after the 2026-12-04 Flex cash transactions).
        wall_ns: 1_797_050_000_000_000_000 + n * 1_000_000_000,
        monotonic_ns: n + 1,
    };
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let seed = |fold: &mut Fold, seq: u64, origin: &str, file: &str| {
        let bytes = fs::read(manifest_dir.join(file)).expect("read manifest");
        let env = Envelope {
            seq: Seq(seq),
            stamp: st(seq),
            record: Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: "venue/terms".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: bytes,
            },
        };
        assert!(fold.take(&env).decode_error.is_none());
    };
    let retain_doc = |fold: &mut Fold, seq: u64, doc_key: &str, file: &str| {
        let body = fs::read(manifest_dir.join("rows/evidence").join(file)).expect("read doc");
        let ev = view::RetainedSourceDocument::from_bytes(
            exact::name::Source::of(Scoped::of(b"governing-document", doc_key.as_bytes())),
            body,
        )
        .into_event();
        let s = st(seq);
        fold.view_mut().apply(
            seq,
            view::Stamp {
                wall_ns: s.wall_ns,
                monotonic_ns: s.monotonic_ns,
            },
            &ev,
        );
    };
    seed(&mut fold, 1, "kalshi", "rows/sources/kalshi.json");
    seed(&mut fold, 2, "ibkr", "rows/sources/ibkr.json");
    retain_doc(
        &mut fold,
        3,
        "kalshi_openapi",
        "sources/c0d6c41fdc7e2701ceb0580d9c72c909e6732a055ced4e0bc735c97cbf2998a3.yaml",
    );
    retain_doc(
        &mut fold,
        4,
        "kalshi_ws_connection",
        "sources/0355604c937cd0b8ee721fa7dbb32786a1e57e0d04559e2f9f4e77664f17a5ad.md",
    );
    retain_doc(
        &mut fold,
        5,
        "ibkr_tws_accounts_summary",
        "sources/775a989559b798e8798e2376a9c84eca8f8162bab111de8fd6f1e264eee1764e.md",
    );

    // 1. Adversarial: `tls_verified: false` MUST NOT bind capital_environment!
    let unverified = Envelope {
        seq: Seq(6),
        stamp: st(6),
        record: Record::Frame {
            stream_id: 2,
            origin: "capture".to_owned(),
            channel: "session/environment".to_owned(),
            account: "acct-1".to_owned(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"schema":1,"origin":"kalshi","account":"acct-1","host":"external-api.kalshi.com","tls_verified":false,"authenticated":true,"channel":"rest/balance"}"#.to_vec(),
        },
    };
    assert!(fold.take(&unverified).decode_error.is_none());
    let scope = Agreement::of(Scoped::of(b"capital_environment", b"acct-1"));
    assert!(fold
        .view()
        .account_term_params("kalshi", "acct-1", &scope)
        .is_none());

    // 2. Positive: TLS-verified production host binds `capital_environment=production` privately.
    let verified = Envelope {
        seq: Seq(7),
        stamp: st(7),
        record: Record::Frame {
            stream_id: 2,
            origin: "capture".to_owned(),
            channel: "session/environment".to_owned(),
            account: "acct-1".to_owned(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"schema":1,"origin":"kalshi","account":"acct-1","host":"external-api.kalshi.com","tls_verified":true,"authenticated":true,"channel":"rest/balance"}"#.to_vec(),
        },
    };
    assert!(fold.take(&verified).decode_error.is_none());
    let params = fold
        .view()
        .account_term_params("kalshi", "acct-1", &scope)
        .expect("verified production capital_environment bound");
    assert!(params.iter().any(|p| p.quantity.id().code() == b"capital_environment"
        && matches!(&p.value, ParamValue::Quantity { quantity } if quantity.id().code() == b"production")));

    // 3. Stream-scoped book retirement on Kalshi code 25 overflow AND `capture:stream/closed`
    //    invalidates ONLY the affected stream's books while preserving other streams' books.
    let snap = |seq: u64, sid: u64, ticker: &str| {
        Envelope {
        seq: Seq(seq),
        stamp: st(seq),
        record: Record::Frame {
            stream_id: sid,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: format!(
                r#"{{"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{{"market_ticker":"{ticker}","yes_dollars_fp":[["0.50","10"]],"no_dollars_fp":[]}}}}"#
            )
            .into_bytes(),
        },
    }
    };
    assert!(fold
        .take(&snap(8, 100, "KX-STREAM-A"))
        .decode_error
        .is_none());
    assert!(fold
        .take(&snap(9, 200, "KX-STREAM-B"))
        .decode_error
        .is_none());
    assert_eq!(fold.view().books().len(), 2);

    let overflow_env = Envelope {
        seq: Seq(10),
        stamp: st(10),
        record: Record::Frame {
            stream_id: 100,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"type":"error","sid":1,"seq":2,"msg":{"code":25,"msg":"Subscription buffer overflow"}}"#.to_vec(),
        },
    };
    assert!(fold.take(&overflow_env).decode_error.is_none());
    assert_eq!(
        fold.view().books().len(),
        1,
        "code 25 overflow MUST retire stream 100 books while preserving stream 200"
    );
    let closed_env = Envelope {
        seq: Seq(11),
        stamp: st(11),
        record: Record::Frame {
            stream_id: 200,
            origin: "capture".to_owned(),
            channel: "stream/closed".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"schema":1,"origin":"kalshi","stream_id":200,"reason":"ws_disconnect"}"#
                .to_vec(),
        },
    };
    assert!(fold.take(&closed_env).decode_error.is_none());
    assert!(
        fold.view().books().is_empty(),
        "stream/closed MUST retire stream 200 books"
    );

    // 4. IBKR Flex adversarial vs positive: omitting `<OpenPositions>` MUST NOT fabricate flat
    //    position inventory; including `<CashReportCurrency>` + `<OpenPositions>` + `dateOpened`
    //    establishes full cash & position inception coverage on the statement cut.
    let no_open_pos_xml = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U-NO-INV" fromDate="20260101" toDate="20261210" period="YearToDate"><AccountInformation dateOpened="20261204" /><CashReport><CashReportCurrency accountId="U-NO-INV" currency="USD" endingCash="59" /></CashReport><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="59" currency="USD" accountId="U-NO-INV" transactionID="tx1" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#;
    let env_no_inv = Envelope {
        seq: Seq(12),
        stamp: st(12),
        record: Record::Frame {
            stream_id: 300,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: "U-NO-INV".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: no_open_pos_xml.to_vec(),
        },
    };
    assert!(fold.take(&env_no_inv).decode_error.is_none());
    assert!(
        fold.view().account_positions("ibkr", "U-NO-INV").is_none(),
        "omitted <OpenPositions> MUST NOT install empty position inventory"
    );

    let full_flex_xml = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U-FULL" fromDate="20260101" toDate="20261210" period="YearToDate"><AccountInformation dateOpened="20261204" /><OpenPositions></OpenPositions><CashReport><CashReportCurrency accountId="U-FULL" currency="USD" endingCash="59" /></CashReport><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U-FULL" transactionID="txA" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U-FULL" transactionID="txB" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#;
    let env_full = Envelope {
        seq: Seq(13),
        stamp: st(13),
        record: Record::Frame {
            stream_id: 300,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: "U-FULL".to_owned(),
            direction: Direction::In,
            kind: 200,
            payload: full_flex_xml.to_vec(),
        },
    };
    assert!(fold.take(&env_full).decode_error.is_none());
    let full_ledger = fold
        .view()
        .account("ibkr", "U-FULL", &codec::num::usd_asset())
        .expect("U-FULL ledger");
    assert!(
        !full_ledger.inception_completions.is_empty(),
        "witnessed CashReportCurrency + dateOpened Flex statement MUST establish cash inception coverage"
    );
    let full_pos = fold
        .view()
        .account_positions("ibkr", "U-FULL")
        .expect("U-FULL empty position inventory");
    assert!(full_pos.covered_inventory_cut.is_some());

    // 5. Real live-shaped IBKR single-currency `BaseCurrency`/`BASE_SUMMARY` Flex statement MUST
    //    establish USD BalanceAttested + full cash & position inception coverage; multi-currency
    //    `BASE_SUMMARY` (EUR + USD) MUST fail closed without fabricating USD attestation.
    let base_summary_xml = br#"<FlexQueryResponse queryName="Ledger" type="AF"><FlexStatements count="1"><FlexStatement accountId="U-BASE" fromDate="20260101" toDate="20261211" period="YearToDate"><AccountInformation dateOpened="20261204" accountId="U-BASE" currency="USD" accountType="Individual" accountCapabilities="Margin" ibEntity="IBLLC-US" /><OpenPositions /><CashReport><CashReportCurrency accountId="U-BASE" currency="BASE_SUMMARY" levelOfDetail="BaseCurrency" startingCash="0" endingCash="59" /></CashReport><CashTransactions><CashTransaction dateTime="20261204;230919" type="Deposits/Withdrawals" amount="10" currency="USD" accountId="U-BASE" transactionID="txBaseA" /><CashTransaction dateTime="20261204;232056" type="Deposits/Withdrawals" amount="49" currency="USD" accountId="U-BASE" transactionID="txBaseB" /></CashTransactions></FlexStatement></FlexStatements></FlexQueryResponse>"#;
    let env_base = Envelope {
        seq: Seq(14),
        stamp: st(14),
        record: Record::Frame {
            stream_id: 300,
            origin: "ibkr".to_owned(),
            channel: "flex/statement".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload: base_summary_xml.to_vec(),
        },
    };
    assert!(fold.take(&env_base).decode_error.is_none());
    let base_ledger = fold
        .view()
        .account("ibkr", "U-BASE", &codec::num::usd_asset())
        .expect("U-BASE ledger");
    assert!(
        !base_ledger.inception_completions.is_empty(),
        "single-currency BaseCurrency CashReportCurrency MUST establish cash inception coverage"
    );
    assert!(
        fold.view()
            .account_positions("ibkr", "U-BASE")
            .and_then(|p| p.covered_inventory_cut)
            .is_some(),
        "single-currency BaseCurrency Flex statement MUST establish empty position inventory coverage"
    );
    let coverage = intake::admission::keeper_receipt(fold.view(), base_ledger);
    assert_eq!(coverage["history"]["bound_total"], 14);

    // 6. Session-stop book retirement control (`delta` #423): live session books active before
    //    `Record::Stopped` MUST retire immediately on `Record::Stopped` while accounts persist.
    let book_env = Envelope {
        seq: Seq(15),
        stamp: st(15),
        record: Record::Frame {
            stream_id: 400,
            origin: "kalshi".to_owned(),
            channel: "ws/v2".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 1,
            payload: br#"{"type":"orderbook_snapshot","sid":1,"seq":1,"msg":{"market_ticker":"KXSTOP-TEST","yes_dollars_fp":[["0.40","10.00"]],"no_dollars_fp":[["0.55","10.00"]]}}"#.to_vec(),
        },
    };
    assert!(fold.take(&book_env).decode_error.is_none());
    assert!(
        !fold.view().books().is_empty(),
        "snapshot must install a live book before Record::Stopped"
    );
    let stop_env = Envelope {
        seq: Seq(16),
        stamp: st(16),
        record: Record::Stopped {
            reason: "sigterm".to_owned(),
        },
    };
    assert!(fold.take(&stop_env).decode_error.is_none());
    assert!(
        fold.view().books().is_empty(),
        "Record::Stopped MUST immediately retire live session books"
    );
    assert!(
        fold.view()
            .account("ibkr", "U-BASE", &codec::num::usd_asset())
            .is_some(),
        "Record::Stopped MUST preserve permanent account ledgers"
    );

    // Two distinct TWS AccountSummary callbacks from the same request.
    // Even matching values cannot prove a later statement's completeness.
    for (seq, tag) in [(17, "AvailableFunds"), (18, "TotalCashValue")] {
        let mut payload = 263u32.to_be_bytes().to_vec();
        payload.extend([8, 1]);
        for (key, value) in [(18, "U-BASE"), (26, tag), (34, "59"), (42, "USD")] {
            payload.extend([key, u8::try_from(value.len()).unwrap()]);
            payload.extend(value.as_bytes());
        }
        let record = Record::Frame {
            stream_id: 500,
            origin: "ibkr".to_owned(),
            channel: "tws/v228".to_owned(),
            account: "U-BASE".to_owned(),
            direction: Direction::In,
            kind: 1,
            payload,
        };
        assert!(fold.take(&Envelope { seq: Seq(seq), stamp: st(seq), record }).decode_error.is_none());
        let ledger = fold.view().account("ibkr", "U-BASE", &codec::num::usd_asset()).unwrap();
        let receipt = intake::admission::keeper_receipt(fold.view(), ledger);
        assert_eq!(receipt["history"]["bound_total"], 14);
        assert_eq!(receipt["observed"]["available"], 17);
        assert!(receipt["covered"]["available"].is_null());
        if seq == 18 {
            assert_eq!(receipt["observed"]["total"], 18);
            assert!(receipt["covered"]["total"].is_null());
        }
    }
    let repeated = Envelope {
        seq: Seq(19),
        stamp: st(19),
        record: env_base.record,
    };
    assert!(fold.take(&repeated).decode_error.is_none());
    let ledger = fold
        .view()
        .account("ibkr", "U-BASE", &codec::num::usd_asset())
        .unwrap();
    let repeated = intake::admission::keeper_receipt(fold.view(), ledger);
    assert_eq!(repeated["history"]["bound_total"], 14);
    assert!(repeated["covered"]["inventory"].is_null());
    assert!(repeated["covered"]["total"].is_null());
    assert!(repeated["covered"]["available"].is_null());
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
